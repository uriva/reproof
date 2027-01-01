// Desugars pure TypeScript classes (stateless, readonly-field, getter-bearing,
// and mutable stateful classes) into plain module-scope TypeScript functions and
// state records so reproof can prove class-elimination refactors (e.g. class ->
// module-scope functions / state transitions) directly in Lean.
import { dirname, relative, resolve, sep } from "node:path";
import ts from "typescript";
import {
  collectModuleTypes,
  CrossFileTypeLoader,
  isRelativeSpecifier,
  type ModuleTypeEnv,
  type VirtualFileReader,
} from "./resolve-types.js";

export interface DesugarClassesOptions {
  resolveDirs?: readonly string[];
  readFile?: VirtualFileReader;
}

interface TypeSubstEntry {
  node: ts.TypeNode;
  sf: ts.SourceFile;
  fromSubclass: boolean;
  subst?: ReadonlyMap<string, TypeSubstEntry>;
}

interface FieldInfo {
  name: string;
  typeText: string;
  typeNode?: ts.TypeNode;
  initText?: string;
  fromCtorParam: boolean;
  isReadonly: boolean;
  isOptional: boolean;
  node: ts.Node;
  sf: ts.SourceFile;
  definingDepth: number;
  baseTypeParamNames?: ReadonlySet<string>;
  baseTypeSubst?: ReadonlyMap<string, TypeSubstEntry>;
}

interface SuperTargetRef {
  kind: "method" | "getter";
  key: string;
}

interface MethodInfo {
  name: string;
  isGetter: boolean;
  isStatic: boolean;
  isAsync: boolean;
  isVoid: boolean;
  mutates: boolean;
  typeParamsText: string;
  typeParamNames: Set<string>;
  paramsText: string;
  paramNodes: readonly ts.ParameterDeclaration[];
  returnTypeText: string;
  body: ts.Block | ts.Expression;
  node: ts.ClassElement;
  sf: ts.SourceFile;
  definingDepth: number;
  baseTypeParamNames?: ReadonlySet<string>;
  baseTypeSubst?: ReadonlyMap<string, TypeSubstEntry>;
  extraNodeRewrites?: ReadonlyMap<ts.Node, string>;
  superTargets?: Map<ts.Node, SuperTargetRef>;
}

interface ClassInfo {
  name: string;
  node: ts.ClassDeclaration;
  fields: FieldInfo[];
  inlineConstFields: FieldInfo[];
  ctorParams: { name: string; typeText: string; isParamProp: boolean }[];
  ctorPrelude: string[];
  ctorBody?: ts.Block;
  methods: Map<string, MethodInfo>;
  staticMethods: Map<string, MethodInfo>;
  getters: Map<string, MethodInfo>;
  superMethods?: Map<string, MethodInfo>;
  superGetters?: Map<string, MethodInfo>;
  callGraph: Map<string, Set<string>>;
  isStateful: boolean;
  /** Non-undefined when only an isolated subset of members is desugared (e.g. `class extends`). */
  isolatedStateName?: string;
  stateClassTypeParams?: readonly ts.TypeParameterDeclaration[];
  liftedClassTypeParams?: readonly ts.TypeParameterDeclaration[];
}

const memberNameText = (name: ts.PropertyName | ts.MemberName): string | undefined => {
  if (ts.isIdentifier(name)) return name.text;
  if (ts.isPrivateIdentifier(name)) return `__priv_${name.text.slice(1)}`;
  return undefined;
};

const hasModifier = (node: ts.Node, kind: ts.SyntaxKind): boolean => {
  const mods = ts.canHaveModifiers(node) ? ts.getModifiers(node) : undefined;
  return mods?.some((m) => m.kind === kind) ?? false;
};

const isParamProp = (p: ts.ParameterDeclaration): boolean =>
  hasModifier(p, ts.SyntaxKind.PrivateKeyword) ||
  hasModifier(p, ts.SyntaxKind.PublicKeyword) ||
  hasModifier(p, ts.SyntaxKind.ProtectedKeyword) ||
  hasModifier(p, ts.SyntaxKind.ReadonlyKeyword);

function inferFieldTypeFromInit(init: ts.Expression, sf: ts.SourceFile): string | undefined {
  if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) return "string";
  if (ts.isNumericLiteral(init)) return "number";
  if (ts.isBigIntLiteral(init)) return "bigint";
  if (init.kind === ts.SyntaxKind.TrueKeyword || init.kind === ts.SyntaxKind.FalseKeyword) return "boolean";
  if (ts.isNewExpression(init) && ts.isIdentifier(init.expression)) {
    const cname = init.expression.text;
    if (cname === "Set" && init.typeArguments?.length === 1) return `${init.typeArguments[0]!.getText(sf)}[]`;
    return cname;
  }
  return "unknown";
}

const isFunctionThisBoundary = (n: ts.Node): boolean =>
  ts.isFunctionExpression(n) ||
  ts.isFunctionDeclaration(n) ||
  ts.isConstructorDeclaration(n);

const isMemberThisBoundary = (
  n: ts.Node,
): n is ts.MethodDeclaration | ts.GetAccessorDeclaration | ts.SetAccessorDeclaration =>
  ts.isMethodDeclaration(n) ||
  ts.isGetAccessorDeclaration(n) ||
  ts.isSetAccessorDeclaration(n);

const isClassThisBoundary = (n: ts.Node): n is ts.ClassDeclaration | ts.ClassExpression =>
  ts.isClassDeclaration(n) || ts.isClassExpression(n);

const isNestedThisBoundary = (n: ts.Node, rootMethodNode?: ts.Node): boolean =>
  n !== rootMethodNode &&
  (isFunctionThisBoundary(n) || isMemberThisBoundary(n) || isClassThisBoundary(n));

function collectThisMutations(
  body: ts.Block | ts.Expression,
  fieldNames: Set<string>,
  superTargets?: ReadonlyMap<ts.Node, SuperTargetRef>,
): { mutatesField: boolean; calledThisMethods: Set<string> } {
  let mutatesField = false;
  const calledThisMethods = new Set<string>();
  const walk = (n: ts.Node): void => {
    if (isFunctionThisBoundary(n)) return;
    if (isMemberThisBoundary(n)) {
      if (ts.isComputedPropertyName(n.name)) walk(n.name.expression);
      return;
    }
    if (isClassThisBoundary(n)) {
      if (n.heritageClauses) {
        for (const hc of n.heritageClauses) walk(hc);
      }
      for (const m of n.members) {
        if (m.name && ts.isComputedPropertyName(m.name)) walk(m.name.expression);
      }
      return;
    }
    if (ts.isBinaryExpression(n) && ts.isPropertyAccessExpression(n.left) && n.left.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const op = n.operatorToken.kind;
      if (
        op === ts.SyntaxKind.EqualsToken ||
        op === ts.SyntaxKind.PlusEqualsToken ||
        op === ts.SyntaxKind.MinusEqualsToken ||
        op === ts.SyntaxKind.AsteriskEqualsToken
      ) {
        if (fieldNames.has(memberNameText(n.left.name) ?? "")) mutatesField = true;
      }
    }
    if (
      (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
      (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) &&
      ts.isPropertyAccessExpression(n.operand) &&
      n.operand.expression.kind === ts.SyntaxKind.ThisKeyword &&
      fieldNames.has(memberNameText(n.operand.name) ?? "")
    ) {
      mutatesField = true;
    }
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = n.expression.expression;
      const mName = memberNameText(n.expression.name) ?? "";
      if (recv.kind === ts.SyntaxKind.ThisKeyword) {
        calledThisMethods.add(mName);
      } else if (recv.kind === ts.SyntaxKind.SuperKeyword) {
        const superRef = superTargets?.get(n.expression);
        if (superRef && superRef.kind === "method") {
          calledThisMethods.add(superRef.key);
        }
      } else if (
        ts.isPropertyAccessExpression(recv) &&
        recv.expression.kind === ts.SyntaxKind.ThisKeyword &&
        fieldNames.has(memberNameText(recv.name) ?? "") &&
        (mName === "push" || mName === "splice" || mName === "add" || mName === "delete")
      ) {
        mutatesField = true;
      }
    }
    ts.forEachChild(n, walk);
  };
  walk(body);
  return { mutatesField, calledThisMethods };
}

const fieldVar = (name: string): string => `__field_${name}`;

function rewriteCtorStmt(stmt: ts.Statement, sf: ts.SourceFile, fieldNames: ReadonlySet<string>): string {
  const start = stmt.getStart(sf);
  const raw = sf.text.slice(start, stmt.getEnd());
  const replacements: { from: number; to: number; text: string }[] = [];
  const visit = (node: ts.Node): void => {
    if (ts.isPropertyAccessExpression(node) && node.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const prop = memberNameText(node.name) ?? node.name.text;
      if (fieldNames.has(prop)) {
        replacements.push({ from: node.getStart(sf) - start, to: node.getEnd() - start, text: fieldVar(prop) });
        return;
      }
    }
    ts.forEachChild(node, visit);
  };
  visit(stmt);
  if (replacements.length === 0) return raw;
  replacements.sort((a, b) => a.from - b.from);
  let out = "";
  let cursor = 0;
  for (const r of replacements) {
    if (r.from < cursor) continue;
    out += raw.slice(cursor, r.from) + r.text;
    cursor = r.to;
  }
  return out + raw.slice(cursor);
}

function rewriteMethodBody(
  body: ts.Block | ts.Expression,
  sf: ts.SourceFile,
  cls: ClassInfo,
  method: MethodInfo,
): string {
  const inlineMap = new Map(cls.inlineConstFields.map((f) => [f.name, f.initText!]));
  const fieldNameSet = new Set(cls.fields.map((f) => f.name));
  const statePackExpr = `{ ${cls.fields.map((f) => `${f.name}: ${fieldVar(f.name)}`).join(", ")} }`;
  const ctorFieldArgs = cls.fields.map((f) => fieldVar(f.name)).join(", ");
  const liftedTpArgs = cls.liftedClassTypeParams?.length
    ? `<${cls.liftedClassTypeParams.map((tp) => tp.name.text).join(", ")}>`
    : "";
  let tmpCounter = 0;

  const extraRewrites = method.extraNodeRewrites;

  const callTypeArgsFor = (target: MethodInfo, callNode?: ts.CallExpression): string =>
    liftedTpArgs && target.typeParamNames.size === 0 && !callNode?.typeArguments?.length ? liftedTpArgs : "";

  const resolveSuperCall = (
    callExpr: ts.CallExpression,
  ): { key: string; target: MethodInfo } | undefined => {
    if (
      !ts.isPropertyAccessExpression(callExpr.expression) ||
      callExpr.expression.expression.kind !== ts.SyntaxKind.SuperKeyword
    ) {
      return undefined;
    }
    const superRef = method.superTargets?.get(callExpr.expression);
    if (!superRef || superRef.kind !== "method") return undefined;
    const target = cls.superMethods?.get(superRef.key);
    return target ? { key: superRef.key, target } : undefined;
  };

  const resolveThisOrSuperCall = (
    callExpr: ts.CallExpression,
  ): { fnName: string; target: MethodInfo } | undefined => {
    if (!ts.isPropertyAccessExpression(callExpr.expression)) return undefined;
    const recv = callExpr.expression.expression;
    if (recv.kind === ts.SyntaxKind.ThisKeyword) {
      const mName = memberNameText(callExpr.expression.name);
      const target = mName ? cls.methods.get(mName) : undefined;
      return target && mName ? { fnName: `${cls.name}__${mName}`, target } : undefined;
    }
    const superHit = resolveSuperCall(callExpr);
    return superHit ? { fnName: `${cls.name}__${superHit.key}`, target: superHit.target } : undefined;
  };

  const formatInstanceCallCode = (fnName: string, target: MethodInfo, callExpr: ts.CallExpression): string => {
    const argList = callExpr.arguments.map((a) => rewriteExpr(a)).join(", ");
    const allArgs = cls.isStateful
      ? (argList ? `${statePackExpr}, ${argList}` : statePackExpr)
      : (ctorFieldArgs ? (argList ? `${ctorFieldArgs}, ${argList}` : ctorFieldArgs) : argList);
    return `${fnName}${callTypeArgsFor(target, callExpr)}(${allArgs})`;
  };

  const stateAssignsFrom = (tmp: string, isTuple: boolean): string =>
    cls.fields
      .map((f) => `${fieldVar(f.name)} = ${tmp}${isTuple ? "[0]" : ""}.${f.name};`)
      .join(" ");

  const wrapMutatingCallExpr = (callCode: string, target: MethodInfo): string => {
    const tmp = `__st${++tmpCounter}`;
    const assigns = stateAssignsFrom(tmp, !target.isVoid);
    const retVal = target.isVoid ? "undefined" : `${tmp}[1]`;
    return `((${tmp}) => { ${assigns} return ${retVal}; })(${callCode})`;
  };

  const rewriteExpr = (node: ts.Node): string => {
    const directRewrite = extraRewrites?.get(node);
    if (directRewrite !== undefined) return directRewrite;
    // `await super.mutating(...)` in expression position
    if (ts.isAwaitExpression(node) && ts.isCallExpression(node.expression)) {
      const superHit = resolveSuperCall(node.expression);
      if (superHit && cls.isStateful && superHit.target.mutates) {
        const callCode = formatInstanceCallCode(`${cls.name}__${superHit.key}`, superHit.target, node.expression);
        return wrapMutatingCallExpr(`await ${callCode}`, superHit.target);
      }
    }
    // ClassName.staticMethod(args) or this.staticMethod(args) inside static method
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)) {
      const recv = node.expression.expression;
      const mName = memberNameText(node.expression.name);
      if (mName && cls.staticMethods.has(mName)) {
        const isStaticSelf =
          (method.isStatic && recv.kind === ts.SyntaxKind.ThisKeyword) ||
          (ts.isIdentifier(recv) && recv.text === cls.name);
        if (isStaticSelf) {
          const argList = node.arguments.map((a) => rewriteExpr(a)).join(", ");
          return `${cls.name}__${mName}(${argList})`;
        }
      }
    }
    // super.method(args)
    if (ts.isCallExpression(node)) {
      const superHit = resolveSuperCall(node);
      if (superHit) {
        const callCode = formatInstanceCallCode(`${cls.name}__${superHit.key}`, superHit.target, node);
        if (cls.isStateful && superHit.target.mutates) {
          return wrapMutatingCallExpr(callCode, superHit.target);
        }
        return callCode;
      }
    }
    // super.getter
    if (ts.isPropertyAccessExpression(node) && node.expression.kind === ts.SyntaxKind.SuperKeyword) {
      const superRef = method.superTargets?.get(node);
      if (superRef && superRef.kind === "getter") {
        const getterTarget = cls.superGetters?.get(superRef.key);
        const tArgs = getterTarget ? callTypeArgsFor(getterTarget) : "";
        if (cls.isStateful) return `${cls.name}__${superRef.key}${tArgs}(${statePackExpr})`;
        return `${cls.name}__${superRef.key}${tArgs}(${ctorFieldArgs})`;
      }
    }
    // this.method(args)
    if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      node.expression.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      const mName = memberNameText(node.expression.name);
      const target = mName ? cls.methods.get(mName) : undefined;
      if (target && mName) {
        return formatInstanceCallCode(`${cls.name}__${mName}`, target, node);
      }
    }
    // this.field or this.getter
    if (ts.isPropertyAccessExpression(node) && node.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const prop = memberNameText(node.name) ?? node.name.text;
      if (inlineMap.has(prop)) return `(${inlineMap.get(prop)!})`;
      if (cls.getters.has(prop)) {
        const getterTarget = cls.getters.get(prop)!;
        const tArgs = callTypeArgsFor(getterTarget);
        if (cls.isStateful) return `${cls.name}__${prop}${tArgs}(${statePackExpr})`;
        return `${cls.name}__${prop}${tArgs}(${ctorFieldArgs})`;
      }
      if (fieldNameSet.has(prop)) return fieldVar(prop);
      return cls.isStateful ? `__self.${prop}` : prop;
    }
    // Reconstruct node preserving structure by replacing rewritten child spans
    return rewriteSpan(node);
  };

  const rewriteStmt = (stmt: ts.Statement): string => {
    // Bare `return;` in a void mutating method -> return updated state record
    if (ts.isReturnStatement(stmt)) {
      if (cls.isStateful && method.mutates) {
        if (!stmt.expression) return `return ${statePackExpr};`;
        const awaited = ts.isAwaitExpression(stmt.expression);
        const inner = awaited ? stmt.expression.expression : stmt.expression;
        if (ts.isCallExpression(inner)) {
          const superHit = resolveSuperCall(inner);
          if (superHit && superHit.target.mutates && !superHit.target.isVoid) {
            const callCode = formatInstanceCallCode(`${cls.name}__${superHit.key}`, superHit.target, inner);
            const tmp = `__st${++tmpCounter}`;
            const awaitKw = awaited || (method.isAsync && superHit.target.isAsync) ? "await " : "";
            return `{ const ${tmp} = ${awaitKw}${callCode}; ${stateAssignsFrom(tmp, true)} return [${statePackExpr}, ${tmp}[1]]; }`;
          }
        }
        if (method.isAsync) {
          const tmp = `__ret${++tmpCounter}`;
          return `{ const ${tmp} = await (${rewriteExpr(stmt.expression)}); return [${statePackExpr}, ${tmp}]; }`;
        }
        const exprMut = collectThisMutations(stmt.expression, fieldNameSet, method.superTargets);
        const callsMutating =
          exprMut.mutatesField ||
          [...exprMut.calledThisMethods].some(
            (k) => cls.methods.get(k)?.mutates || cls.superMethods?.get(k)?.mutates,
          );
        if (callsMutating) {
          const tmp = `__ret${++tmpCounter}`;
          return `{ const ${tmp} = ${rewriteExpr(stmt.expression)}; return [${statePackExpr}, ${tmp}]; }`;
        }
        return `return [${statePackExpr}, ${rewriteExpr(stmt.expression)}];`;
      }
      if (!stmt.expression) return "return;";
      return `return ${rewriteExpr(stmt.expression)};`;
    }
    // Single-var declaration initialized from a non-void mutating `super.m(...)` call
    if (cls.isStateful && ts.isVariableStatement(stmt) && stmt.declarationList.declarations.length === 1) {
      const decl = stmt.declarationList.declarations[0]!;
      if (decl.initializer) {
        const awaited = ts.isAwaitExpression(decl.initializer);
        const callExpr = awaited ? decl.initializer.expression : decl.initializer;
        if (ts.isCallExpression(callExpr)) {
          const superHit = resolveSuperCall(callExpr);
          if (superHit && superHit.target.mutates && !superHit.target.isVoid) {
            const callCode = formatInstanceCallCode(`${cls.name}__${superHit.key}`, superHit.target, callExpr);
            const tmp = `__st${++tmpCounter}`;
            const awaitKw = awaited ? "await " : "";
            const kw =
              stmt.declarationList.flags & ts.NodeFlags.Const
                ? "const"
                : stmt.declarationList.flags & ts.NodeFlags.Let
                  ? "let"
                  : "var";
            const typeAnn = decl.type ? `: ${rewriteSpan(decl.type)}` : "";
            return `const ${tmp} = ${awaitKw}${callCode}; ${stateAssignsFrom(tmp, true)} ${kw} ${decl.name.getText(sf)}${typeAnn} = ${tmp}[1];`;
          }
        }
      }
    }
    // Statement-level call to a mutating `this.other(a);` or `super.other(a);`
    if (cls.isStateful && ts.isExpressionStatement(stmt)) {
      const awaited = ts.isAwaitExpression(stmt.expression);
      const callExpr = awaited ? stmt.expression.expression : stmt.expression;
      if (ts.isCallExpression(callExpr)) {
        const hit = resolveThisOrSuperCall(callExpr);
        const isSuper = hit !== undefined && resolveSuperCall(callExpr) !== undefined;
        if (hit && hit.target.mutates && (hit.target.isVoid || isSuper)) {
          const callCode = formatInstanceCallCode(hit.fnName, hit.target, callExpr);
          const tmp = `__st${++tmpCounter}`;
          const awaitKw = awaited ? "await " : "";
          return `{ const ${tmp} = ${awaitKw}${callCode}; ${stateAssignsFrom(tmp, !hit.target.isVoid)} }`;
        }
      }
    }
    if (ts.isBlock(stmt)) {
      return `{\n${stmt.statements.map((s) => `  ${rewriteStmt(s)}`).join("\n")}\n}`;
    }
    if (ts.isIfStatement(stmt)) {
      const cond = rewriteExpr(stmt.expression);
      const thenS = rewriteStmt(stmt.thenStatement);
      const elseS = stmt.elseStatement ? ` else ${rewriteStmt(stmt.elseStatement)}` : "";
      return `if (${cond}) ${thenS}${elseS}`;
    }
    return rewriteSpan(stmt);
  };

  const rewriteSpan = (node: ts.Node): string => {
    const start = node.getStart(sf);
    const end = node.getEnd();
    const raw = sf.text.slice(start, end);
    const replacements: { from: number; to: number; text: string }[] = [];
    const visitNestedBoundaryChildren = (boundary: ts.Node, outerInNestedThis: boolean): void => {
      if (isMemberThisBoundary(boundary)) {
        if (ts.isComputedPropertyName(boundary.name)) visit(boundary.name.expression, outerInNestedThis);
        ts.forEachChild(boundary, (sub) => {
          if (sub !== boundary.name) visit(sub, true);
        });
        return;
      }
      if (isClassThisBoundary(boundary)) {
        if (boundary.heritageClauses) {
          for (const hc of boundary.heritageClauses) visit(hc, outerInNestedThis);
        }
        for (const member of boundary.members) {
          if (member.name && ts.isComputedPropertyName(member.name)) {
            visit(member.name.expression, outerInNestedThis);
          }
          ts.forEachChild(member, (sub) => {
            if (sub !== member.name) visit(sub, true);
          });
        }
        return;
      }
      ts.forEachChild(boundary, (sub) => visit(sub, true));
    };
    const visit = (child: ts.Node, inNestedThis: boolean): void => {
      const directRewrite = extraRewrites?.get(child);
      if (directRewrite !== undefined) {
        replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: directRewrite });
        return;
      }
      if (isNestedThisBoundary(child, method.node)) {
        visitNestedBoundaryChildren(child, inNestedThis);
        return;
      }
      if (!inNestedThis && ts.isAwaitExpression(child) && ts.isCallExpression(child.expression)) {
        const superHit = resolveSuperCall(child.expression);
        if (superHit && cls.isStateful && superHit.target.mutates) {
          replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
          return;
        }
      }
      if (ts.isCallExpression(child) && ts.isPropertyAccessExpression(child.expression)) {
        const recv = child.expression.expression;
        const mName = memberNameText(child.expression.name);
        if (
          !inNestedThis &&
          recv.kind === ts.SyntaxKind.SuperKeyword &&
          resolveSuperCall(child) !== undefined
        ) {
          replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
          return;
        }
        if (
          mName &&
          ((!inNestedThis && recv.kind === ts.SyntaxKind.ThisKeyword && (cls.methods.has(mName) || (method.isStatic && cls.staticMethods.has(mName)))) ||
            (ts.isIdentifier(recv) && recv.text === cls.name && cls.staticMethods.has(mName)))
        ) {
          replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
          return;
        }
      }
      if (!inNestedThis && ts.isPropertyAccessExpression(child)) {
        if (child.expression.kind === ts.SyntaxKind.ThisKeyword) {
          replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
          return;
        }
        if (child.expression.kind === ts.SyntaxKind.SuperKeyword && method.superTargets?.get(child)?.kind === "getter") {
          replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
          return;
        }
      }
      ts.forEachChild(child, (sub) => visit(sub, inNestedThis));
    };
    if (isNestedThisBoundary(node, method.node)) {
      visitNestedBoundaryChildren(node, false);
    } else {
      ts.forEachChild(node, (sub) => visit(sub, false));
    }
    if (replacements.length === 0) return raw;
    replacements.sort((a, b) => a.from - b.from);
    let out = "";
    let cursor = 0;
    for (const r of replacements) {
      if (r.from < cursor) continue;
      out += raw.slice(cursor, r.from) + r.text;
      cursor = r.to;
    }
    return out + raw.slice(cursor);
  };

  if (!ts.isBlock(body)) {
    const exprOut = rewriteExpr(body);
    if (cls.isStateful && method.mutates) {
      return method.isVoid ? `  ${exprOut};\n  return ${statePackExpr};` : `  return [${statePackExpr}, ${exprOut}];`;
    }
    return `  return ${exprOut};`;
  }
  const stmtsOut = body.statements.map((s) => `  ${rewriteStmt(s)}`);
  if (cls.isStateful && method.mutates && method.isVoid) {
    stmtsOut.push(`  return ${statePackExpr};`);
  }
  return stmtsOut.join("\n");
}

function rewriteTopLevelFunction(
  node: ts.Node,
  sf: ts.SourceFile,
  classes: Map<string, ClassInfo>,
): string {
  const start = node.getStart(sf);
  const raw = sf.text.slice(start, node.getEnd());
  // Track local variables initialized with `new ClassName(...)`
  const instVars = new Map<string, ClassInfo>();
  const scanVars = (n: ts.Node): void => {
    if (
      ts.isVariableDeclaration(n) &&
      ts.isIdentifier(n.name) &&
      n.initializer &&
      ts.isNewExpression(n.initializer) &&
      ts.isIdentifier(n.initializer.expression)
    ) {
      const cls = classes.get(n.initializer.expression.text);
      if (cls) instVars.set(n.name.text, cls);
    }
    ts.forEachChild(n, scanVars);
  };
  scanVars(node);
  if (instVars.size === 0 && !containsNewClass(node, classes)) return raw;

  let tmpCounter = 0;
  const rewriteNode = (n: ts.Node): string => {
    // `const s = new C(args);` -> `let s: C__State = C__new(args);`
    if (ts.isVariableStatement(n) && n.declarationList.declarations.length === 1) {
      const decl = n.declarationList.declarations[0]!;
      if (
        ts.isIdentifier(decl.name) &&
        decl.initializer &&
        ts.isNewExpression(decl.initializer) &&
        ts.isIdentifier(decl.initializer.expression)
      ) {
        const cls = classes.get(decl.initializer.expression.text);
        if (cls) {
          const args = (decl.initializer.arguments ?? []).map((a) => rewriteNode(a)).join(", ");
          const kw = cls.isStateful ? "let" : "const";
          return `${kw} ${decl.name.text}: ${cls.name}__State = ${cls.name}__new(${args});`;
        }
      }
      // `const r = s.mutValMethod(args);`
      if (
        ts.isIdentifier(decl.name) &&
        decl.initializer &&
        ts.isCallExpression(decl.initializer) &&
        ts.isPropertyAccessExpression(decl.initializer.expression) &&
        ts.isIdentifier(decl.initializer.expression.expression)
      ) {
        const vName = decl.initializer.expression.expression.text;
        const mName = decl.initializer.expression.name.text;
        const cls = instVars.get(vName);
        const method = cls?.methods.get(mName);
        if (cls && method && cls.isStateful && method.mutates && !method.isVoid) {
          const args = decl.initializer.arguments.map((a) => rewriteNode(a)).join(", ");
          const allArgs = args ? `${vName}, ${args}` : vName;
          const tmp = `__call${++tmpCounter}`;
          return `const ${tmp} = ${cls.name}__${mName}(${allArgs}); ${vName} = ${tmp}[0]; const ${decl.name.text} = ${tmp}[1];`;
        }
      }
    }
    // `s.mutVoidMethod(args);` -> `s = C__mutVoidMethod(s, args);`
    if (
      ts.isExpressionStatement(n) &&
      ts.isCallExpression(n.expression) &&
      ts.isPropertyAccessExpression(n.expression.expression) &&
      ts.isIdentifier(n.expression.expression.expression)
    ) {
      const vName = n.expression.expression.expression.text;
      const mName = n.expression.expression.name.text;
      const cls = instVars.get(vName);
      const method = cls?.methods.get(mName);
      if (cls && method && cls.isStateful && method.mutates && method.isVoid) {
        const args = n.expression.arguments.map((a) => rewriteNode(a)).join(", ");
        const allArgs = args ? `${vName}, ${args}` : vName;
        return `${vName} = ${cls.name}__${mName}(${allArgs});`;
      }
    }
    // `new C(args).m(mArgs)` or `s.readOnlyMethod(args)`
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = n.expression.expression;
      const mName = n.expression.name.text;
      if (ts.isIdentifier(recv)) {
        const cls = instVars.get(recv.text);
        const method = cls?.methods.get(mName);
        if (cls && method) {
          const args = n.arguments.map((a) => rewriteNode(a)).join(", ");
          if (cls.isStateful) {
            const allArgs = args ? `${recv.text}, ${args}` : recv.text;
            return `${cls.name}__${mName}(${allArgs})`;
          }
          const fieldArgs = cls.fields.map((f) => `${recv.text}.${f.name}`).join(", ");
          const allArgs = fieldArgs ? (args ? `${fieldArgs}, ${args}` : fieldArgs) : args;
          return `${cls.name}__${mName}(${allArgs})`;
        }
      }
      if (ts.isNewExpression(recv) && ts.isIdentifier(recv.expression)) {
        const cls = classes.get(recv.expression.text);
        const method = cls?.methods.get(mName);
        if (cls && method && !cls.isStateful) {
          const cArgs = (recv.arguments ?? []).map((a) => rewriteNode(a)).join(", ");
          const mArgs = n.arguments.map((a) => rewriteNode(a)).join(", ");
          const allArgs = cArgs ? (mArgs ? `${cArgs}, ${mArgs}` : cArgs) : mArgs;
          return `${cls.name}__${mName}(${allArgs})`;
        }
      }
    }
    // `s.getter`
    if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression)) {
      const recvName = n.expression.text;
      const cls = instVars.get(recvName);
      const getter = cls?.getters.get(n.name.text);
      if (cls && getter) {
        if (cls.isStateful) return `${cls.name}__${n.name.text}(${recvName})`;
        const fieldArgs = cls.fields.map((f) => `${recvName}.${f.name}`).join(", ");
        return `${cls.name}__${n.name.text}(${fieldArgs})`;
      }
    }
    // Recurse on children via span replacement
    const nStart = n.getStart(sf);
    const nRaw = sf.text.slice(nStart, n.getEnd());
    const reps: { from: number; to: number; text: string }[] = [];
    ts.forEachChild(n, (child) => {
      const replaced = rewriteNode(child);
      const cStart = child.getStart(sf) - nStart;
      const cEnd = child.getEnd() - nStart;
      if (replaced !== nRaw.slice(cStart, cEnd)) {
        reps.push({ from: cStart, to: cEnd, text: replaced });
      }
    });
    if (reps.length === 0) return nRaw;
    reps.sort((a, b) => a.from - b.from);
    let out = "";
    let cur = 0;
    for (const r of reps) {
      if (r.from < cur) continue;
      out += nRaw.slice(cur, r.from) + r.text;
      cur = r.to;
    }
    return out + nRaw.slice(cur);
  };

  return rewriteNode(node);
}

function containsNewClass(node: ts.Node, classes: Map<string, ClassInfo>): boolean {
  let found = false;
  const walk = (n: ts.Node): void => {
    if (ts.isNewExpression(n) && ts.isIdentifier(n.expression) && classes.has(n.expression.text)) {
      found = true;
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(node);
  return found;
}

function collectBoundNames(b: ts.BindingName, out: Set<string>): void {
  if (ts.isIdentifier(b)) out.add(b.text);
  else if (ts.isObjectBindingPattern(b)) {
    for (const el of b.elements) collectBoundNames(el.name, out);
  } else if (ts.isArrayBindingPattern(b)) {
    for (const el of b.elements) if (ts.isBindingElement(el)) collectBoundNames(el.name, out);
  }
}

export function collectReferencedIds(
  root: ts.Node,
  out: Set<string> = new Set(),
  outerBound: ReadonlySet<string> = new Set(),
  className?: string,
  disambiguatedStaticNames?: ReadonlySet<string>,
  isStaticContext = false,
): Set<string> {
  const staticMemberRef = (mName: string): string =>
    disambiguatedStaticNames?.has(mName) ? `${className}__static__${mName}` : `${className}__${mName}`;
  const isScopeNode = (n: ts.Node): n is ts.FunctionLikeDeclarationBase =>
    ts.isFunctionDeclaration(n) ||
    ts.isFunctionExpression(n) ||
    ts.isArrowFunction(n) ||
    ts.isMethodDeclaration(n) ||
    ts.isConstructorDeclaration(n) ||
    ts.isGetAccessorDeclaration(n) ||
    ts.isSetAccessorDeclaration(n);

  const isNonReferenceIdent = (n: ts.Identifier): boolean => {
    const p = n.parent;
    if (!p) return false;
    if (ts.isPropertyAccessExpression(p) && p.name === n) return true;
    if (ts.isPropertyAssignment(p) && p.name === n) return true;
    if (ts.isPropertySignature(p) && p.name === n) return true;
    if (ts.isMethodSignature(p) && p.name === n) return true;
    if (ts.isMethodDeclaration(p) && p.name === n) return true;
    if (ts.isGetAccessorDeclaration(p) && p.name === n) return true;
    if (ts.isSetAccessorDeclaration(p) && p.name === n) return true;
    if (ts.isPropertyDeclaration(p) && p.name === n) return true;
    if (ts.isVariableDeclaration(p) && p.name === n) return true;
    if (ts.isParameter(p) && p.name === n) return true;
    if ((ts.isFunctionDeclaration(p) || ts.isFunctionExpression(p)) && p.name === n) return true;
    if ((ts.isClassDeclaration(p) || ts.isClassExpression(p)) && p.name === n) return true;
    if ((ts.isInterfaceDeclaration(p) || ts.isTypeAliasDeclaration(p)) && p.name === n) return true;
    if ((ts.isEnumDeclaration(p) || ts.isEnumMember(p)) && p.name === n) return true;
    if ((ts.isTypeParameterDeclaration(p) || ts.isModuleDeclaration(p)) && p.name === n) return true;
    if (ts.isBindingElement(p) && (p.propertyName === n || p.name === n)) return true;
    if (ts.isImportClause(p) || ts.isImportSpecifier(p) || ts.isNamespaceImport(p)) return true;
    if (ts.isExportSpecifier(p) && p.name === n && p.propertyName) return true;
    if (ts.isLabeledStatement(p) && p.label === n) return true;
    if ((ts.isBreakStatement(p) || ts.isContinueStatement(p)) && p.label === n) return true;
    return false;
  };

  const walk = (n: ts.Node, bound: ReadonlySet<string>): void => {
    if (className) {
      if (ts.isPropertyAccessExpression(n)) {
        const mName = memberNameText(n.name);
        if (mName) {
          if (n.expression.kind === ts.SyntaxKind.ThisKeyword) {
            out.add(isStaticContext ? staticMemberRef(mName) : `${className}__${mName}`);
            return;
          }
          if (n.expression.kind === ts.SyntaxKind.SuperKeyword) {
            out.add(isStaticContext ? `${className}__superstatic__${mName}` : `${className}__super__${mName}`);
            return;
          }
          if (ts.isIdentifier(n.expression) && n.expression.text === className && !bound.has(className)) {
            out.add(staticMemberRef(mName));
            return;
          }
        }
      } else if (
        ts.isVariableDeclaration(n) &&
        n.initializer?.kind === ts.SyntaxKind.ThisKeyword &&
        ts.isObjectBindingPattern(n.name)
      ) {
        let hasRest = false;
        for (const el of n.name.elements) {
          if (el.dotDotDotToken) {
            hasRest = true;
          } else {
            const propNode = el.propertyName ?? (ts.isIdentifier(el.name) ? el.name : undefined);
            const mName = propNode && (ts.isIdentifier(propNode) || ts.isPrivateIdentifier(propNode))
              ? memberNameText(propNode)
              : undefined;
            if (mName) out.add(`${className}__${mName}`);
            else hasRest = true;
          }
          if (el.propertyName && ts.isComputedPropertyName(el.propertyName)) {
            walk(el.propertyName.expression, bound);
          }
          if (!ts.isIdentifier(el.name)) walk(el.name, bound);
          if (el.initializer) walk(el.initializer, bound);
        }
        if (hasRest) out.add(`${className}__*`);
        return;
      } else if (n.kind === ts.SyntaxKind.ThisKeyword || n.kind === ts.SyntaxKind.SuperKeyword) {
        // Escaping or dynamically-indexed `this` / `super` (e.g. `this[key]`, `fn(this)`, `return this`, `super[k]`).
        out.add(`${className}__*`);
        return;
      }
    }
    if (ts.isIdentifier(n)) {
      if (!bound.has(n.text) && !isNonReferenceIdent(n)) out.add(n.text);
      return;
    }
    if (ts.isImportDeclaration(n) || ts.isImportEqualsDeclaration(n)) return;
    if (isScopeNode(n)) {
      const next = new Set(bound);
      for (const p of n.parameters) collectBoundNames(p.name, next);
      if (n.name && ts.isIdentifier(n.name) && (ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) {
        next.add(n.name.text);
      }
      if (n.body) {
        const collectLocals = (inner: ts.Node): void => {
          if (inner !== n && isScopeNode(inner)) return;
          if (ts.isVariableDeclaration(inner)) collectBoundNames(inner.name, next);
          ts.forEachChild(inner, collectLocals);
        };
        collectLocals(n.body);
      }
      ts.forEachChild(n, (c) => walk(c, next));
      return;
    }
    ts.forEachChild(n, (c) => walk(c, bound));
  };

  walk(root, outerBound);
  return out;
}

function classSkipReason(stmt: ts.ClassDeclaration): string {
  if (stmt.typeParameters?.length) return "generic classes are not supported in the reproof subset";
  if (stmt.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)) {
    return "class 'extends' inheritance is not supported in the reproof subset";
  }
  for (const member of stmt.members) {
    if (ts.isPropertyDeclaration(member) && !hasModifier(member, ts.SyntaxKind.StaticKeyword)) {
      if (!memberNameText(member.name)) return "computed class property names are not supported";
    } else if (ts.isMethodDeclaration(member)) {
      const mName = memberNameText(member.name);
      if (!mName) return "computed method names are not supported";
      if (!member.body) return `method '${mName}' has no body`;
    } else if (ts.isGetAccessorDeclaration(member) && !hasModifier(member, ts.SyntaxKind.StaticKeyword)) {
      const gName = memberNameText(member.name);
      if (!gName) return "computed getter names are not supported";
      if (!member.body) return `getter '${gName}' has no body`;
    }
  }
  return `class '${stmt.name?.text ?? "<anonymous>"}' is not reachable from entry`;
}

export interface DesugarClassesResult {
  source: string;
  skippedClasses: Map<string, string>;
}

function unwrapObjectLiteralExpr(expr: ts.Expression): ts.ObjectLiteralExpression | undefined {
  let cur: ts.Expression = expr;
  for (;;) {
    if (ts.isParenthesizedExpression(cur) || ts.isSatisfiesExpression(cur)) {
      cur = cur.expression;
      continue;
    }
    if (
      ts.isAsExpression(cur) &&
      ts.isTypeReferenceNode(cur.type) &&
      ts.isIdentifier(cur.type.typeName) &&
      cur.type.typeName.text === "const"
    ) {
      cur = cur.expression;
      continue;
    }
    break;
  }
  return ts.isObjectLiteralExpression(cur) ? cur : undefined;
}

function nodeContainsThisSuperOrArguments(root: ts.Node): boolean {
  let found = false;
  const walk = (n: ts.Node): void => {
    if (found) return;
    if (
      n.kind === ts.SyntaxKind.ThisKeyword ||
      n.kind === ts.SyntaxKind.SuperKeyword ||
      ts.isMetaProperty(n)
    ) {
      found = true;
      return;
    }
    if (ts.isIdentifier(n) && n.text === "arguments") {
      const p = n.parent;
      const isPropName =
        p &&
        ((ts.isPropertyAccessExpression(p) && p.name === n) ||
          (ts.isPropertyAssignment(p) && p.name === n) ||
          (ts.isPropertySignature(p) && p.name === n));
      if (!isPropName) {
        found = true;
        return;
      }
    }
    ts.forEachChild(n, walk);
  };
  walk(root);
  return found;
}

/** Soundly desugar a targeted stateless method/getter inside a top-level `const`
 *  object literal (`export const obj = { async m(x: T): R { ... } }`) into a
 *  standalone exported function `obj__m` when `entryName` is `obj__m`. Rejects
 *  spreads, setters/duplicates on the target name, generators, `this`/`super`/
 *  `arguments`/`new.target`, and self-references to `obj`. */
function desugarTargetedObjectLiteralMethod(
  sf: ts.SourceFile,
  sourceText: string,
  entryName: string,
  fail: (node: ts.Node, msg: string) => never,
): string | undefined {
  const sepIdx = entryName.indexOf("__");
  if (sepIdx <= 0) return undefined;
  const objName = entryName.slice(0, sepIdx);
  const memberName = entryName.slice(sepIdx + 2);
  if (!objName || !memberName || memberName.includes("__")) return undefined;

  // Do not intercept if `objName` is declared as a class.
  for (const stmt of sf.statements) {
    if (ts.isClassDeclaration(stmt) && stmt.name?.text === objName) return undefined;
  }

  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt)) continue;
    const decl = stmt.declarationList.declarations.find(
      (d) => ts.isIdentifier(d.name) && d.name.text === objName && d.initializer !== undefined,
    );
    if (!decl || !decl.initializer) continue;
    const obj = unwrapObjectLiteralExpr(decl.initializer);
    if (!obj) return undefined;
    if ((stmt.declarationList.flags & ts.NodeFlags.Const) === 0) {
      fail(stmt, `mutable object literal '${objName}' cannot be desugared into a standalone function`);
    }

    let matchedProp: ts.ObjectLiteralElementLike | undefined;
    let matchCount = 0;
    const objPropKey = (name: ts.PropertyName | undefined): string | undefined => {
      if (!name) return undefined;
      if (ts.isIdentifier(name)) return name.text;
      if (ts.isStringLiteral(name) || ts.isNoSubstitutionTemplateLiteral(name) || ts.isNumericLiteral(name)) return name.text;
      return undefined;
    };
    for (const prop of obj.properties) {
      if (ts.isSpreadAssignment(prop)) {
        fail(prop, `object literal '${objName}' with spread property cannot be desugared`);
      }
      if ("name" in prop && prop.name && ts.isComputedPropertyName(prop.name)) {
        fail(prop, `object literal '${objName}' with computed property name cannot be desugared`);
      }
      if (ts.isSetAccessorDeclaration(prop) && objPropKey(prop.name) === memberName) {
        fail(prop, `object literal setter '${objName}.${memberName}' is not supported`);
      }
      if (ts.isGetAccessorDeclaration(prop) && objPropKey(prop.name) === memberName) {
        fail(prop, `object literal getter '${objName}.${memberName}' is not supported`);
      }
      const pName =
        (ts.isMethodDeclaration(prop) ||
          ts.isGetAccessorDeclaration(prop) ||
          ts.isPropertyAssignment(prop) ||
          ts.isShorthandPropertyAssignment(prop))
          ? objPropKey(prop.name)
          : undefined;
      if (pName === memberName) {
        matchCount += 1;
        matchedProp = prop;
      }
    }
    if (!matchedProp) return undefined;
    if (matchCount > 1) {
      fail(matchedProp, `duplicate property '${memberName}' in object literal '${objName}' is not supported`);
    }

    let isAsync = false;
    let typeParamsText = "";
    let paramsText = "";
    let retAnn = "";
    let bodyText = "";

    if (ts.isMethodDeclaration(matchedProp)) {
      if (!ts.isIdentifier(matchedProp.name)) return undefined;
      if (matchedProp.asteriskToken) fail(matchedProp, `generator method '${objName}.${memberName}' is not supported`);
      if (!matchedProp.body) fail(matchedProp, `object literal method '${objName}.${memberName}' has no body`);
      isAsync = hasModifier(matchedProp, ts.SyntaxKind.AsyncKeyword);
      typeParamsText = matchedProp.typeParameters?.length
        ? `<${matchedProp.typeParameters.map((tp) => tp.getText(sf)).join(", ")}>`
        : "";
      paramsText = matchedProp.parameters.map((p) => p.getText(sf)).join(", ");
      retAnn = matchedProp.type ? `: ${matchedProp.type.getText(sf)}` : "";
      bodyText = matchedProp.body.getText(sf);
    } else if (
      ts.isPropertyAssignment(matchedProp) &&
      ts.isIdentifier(matchedProp.name) &&
      (ts.isArrowFunction(matchedProp.initializer) || ts.isFunctionExpression(matchedProp.initializer))
    ) {
      const fn = matchedProp.initializer;
      if (ts.isFunctionExpression(fn) && fn.asteriskToken) {
        fail(matchedProp, `generator property '${objName}.${memberName}' is not supported`);
      }
      isAsync = hasModifier(fn, ts.SyntaxKind.AsyncKeyword);
      typeParamsText = fn.typeParameters?.length
        ? `<${fn.typeParameters.map((tp) => tp.getText(sf)).join(", ")}>`
        : "";
      paramsText = fn.parameters.map((p) => p.getText(sf)).join(", ");
      retAnn = fn.type ? `: ${fn.type.getText(sf)}` : "";
      bodyText = ts.isBlock(fn.body) ? fn.body.getText(sf) : `{\n  return (${fn.body.getText(sf)});\n}`;
    } else {
      return undefined;
    }

    if (nodeContainsThisSuperOrArguments(matchedProp)) {
      fail(
        matchedProp,
        `object literal member '${objName}.${memberName}' referencing 'this', 'super', 'arguments', or 'new.target' is not supported`,
      );
    }
    // Reject if `matchedProp` directly OR transitively (through in-file top-level functions/consts/classes)
    // references `objName`, since replacing `const objName = { ... }` would unbind or rebind it to a global.
    const topDecls = new Map<string, ts.Node[]>();
    const addTopDecl = (name: string, n: ts.Node): void => {
      const arr = topDecls.get(name);
      if (arr) arr.push(n);
      else topDecls.set(name, [n]);
    };
    for (const s of sf.statements) {
      if (ts.isFunctionDeclaration(s) && s.name) {
        addTopDecl(s.name.text, s);
      } else if (ts.isVariableStatement(s)) {
        for (const vd of s.declarationList.declarations) {
          if (ts.isIdentifier(vd.name) && vd !== decl) addTopDecl(vd.name.text, vd);
        }
      } else if (ts.isClassDeclaration(s) && s.name) {
        addTopDecl(s.name.text, s);
      }
    }
    const visitedRefs = new Set<string>();
    const refQueue = [...collectReferencedIds(matchedProp)];
    while (refQueue.length > 0) {
      const ref = refQueue.pop()!;
      if (ref === objName) {
        fail(
          matchedProp,
          `object literal member '${objName}.${memberName}' referencing enclosing object '${objName}' is not supported`,
        );
      }
      if (visitedRefs.has(ref)) continue;
      visitedRefs.add(ref);
      for (const targetNode of topDecls.get(ref) ?? []) {
        for (const nextRef of collectReferencedIds(targetNode)) {
          if (!visitedRefs.has(nextRef)) refQueue.push(nextRef);
        }
      }
    }

    const asyncKw = isAsync ? "async " : "";
    const emittedFn = `export ${asyncKw}function ${objName}__${memberName}${typeParamsText}(${paramsText})${retAnn} ${bodyText}`;
    const start = stmt.getStart(sf);
    const end = stmt.getEnd();

    if (stmt.declarationList.declarations.length === 1) {
      return sourceText.slice(0, start) + emittedFn + sourceText.slice(end);
    }
    const remaining = stmt.declarationList.declarations
      .filter((d) => d !== decl)
      .map((d) => d.getText(sf))
      .join(", ");
    const expKw = hasModifier(stmt, ts.SyntaxKind.ExportKeyword) ? "export " : "";
    return sourceText.slice(0, start) + `${expKw}const ${remaining};\n${emittedFn}` + sourceText.slice(end);
  }
  return undefined;
}

export function desugarClasses(
  sourceText: string,
  fileName: string,
  entryName: string,
  fail: (node: ts.Node, msg: string) => never,
  opts?: DesugarClassesOptions,
): DesugarClassesResult {
  const skippedClasses = new Map<string, string>();
  let effectiveText = sourceText;
  let sf = ts.createSourceFile(fileName, effectiveText, ts.ScriptTarget.Latest, true);
  const objDesugared = desugarTargetedObjectLiteralMethod(sf, effectiveText, entryName, fail);
  if (objDesugared !== undefined) {
    effectiveText = objDesugared;
    sf = ts.createSourceFile(fileName, effectiveText, ts.ScriptTarget.Latest, true);
  }
  const hasClass = sf.statements.some((s) => ts.isClassDeclaration(s));
  if (!hasClass) return { source: effectiveText, skippedClasses };
  const rootDir = dirname(resolve(fileName));
  const rootTypeEnv = collectModuleTypes(sf, rootDir);
  const typeLoader = new CrossFileTypeLoader([rootDir, ...(opts?.resolveDirs ?? [])], opts?.readFile);
  const BUILTIN_TYPE_NAMES = new Set([
    "Array", "ReadonlyArray", "Record", "Partial", "Required", "Readonly", "Pick", "Omit",
    "NonNullable", "Exclude", "Extract", "ReturnType", "Parameters", "Awaited", "InstanceType",
    "Promise", "Set", "ReadonlySet", "Map", "ReadonlyMap", "WeakMap", "WeakSet", "Iterable",
    "Error", "TypeError", "RangeError", "RegExp", "Date", "Buffer", "Uint8Array", "ArrayBuffer",
    "Function", "URL", "Symbol", "BigInt",
  ]);
  const BUILTIN_VALUE_NAMES = new Set([
    "Math", "Number", "String", "Boolean", "Array", "Object", "Error", "TypeError", "RangeError",
    "SyntaxError", "Promise", "BigInt", "undefined", "NaN", "Infinity", "isNaN", "isFinite",
    "Map", "Set", "WeakMap", "WeakSet", "Symbol", "JSON", "RegExp", "Date", "Buffer", "Uint8Array",
    "ArrayBuffer", "URL", "isPromise",
    "clearTimeout", "setTimeout", "clearInterval", "setInterval",
    "process", "console", "queueMicrotask",
  ]);
  const isDeclFilePath = (p: string): boolean => /\.d\.[cm]?ts$/i.test(p);

  const hasNewOfClass = (root: ts.Node, className: string): boolean => {
    let found = false;
    const walk = (n: ts.Node): void => {
      if (found) return;
      if (ts.isNewExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === className) {
        found = true;
        return;
      }
      ts.forEachChild(n, walk);
    };
    walk(root);
    return found;
  };

  type BaseBinding =
    | { kind: "import"; importKind: "named" | "default" | "namespace"; spec: string; exportedName?: string; isTypeOnly: boolean }
    | { kind: "exported-type"; exportedName: string }
    | { kind: "exported-value"; exportedName: string; isDefault?: boolean }
    | { kind: "pure-local-const"; initText: string }
    | { kind: "mutable-binding" }
    | { kind: "non-exported" };

  interface SynthesizedBaseDecl {
    alias: string;
    kind: "import" | "const";
    importKind?: "named" | "default" | "namespace";
    spec?: string;
    exportedName?: string;
    isTypeOnly?: boolean;
    initText?: string;
  }

  const baseBindingsCache = new Map<string, Map<string, BaseBinding>>();
  const baseAliasByKey = new Map<string, SynthesizedBaseDecl>();
  const synthesizedBaseDecls: SynthesizedBaseDecl[] = [];
  const usedBaseAliases = new Set<string>();
  let baseAliasCounter = 0;

  const isPurePrimitiveConstExpr = (expr: ts.Expression): boolean => {
    if (
      ts.isNumericLiteral(expr) ||
      ts.isStringLiteral(expr) ||
      ts.isNoSubstitutionTemplateLiteral(expr) ||
      ts.isBigIntLiteral(expr)
    ) {
      return true;
    }
    if (ts.isRegularExpressionLiteral(expr)) {
      // Reject stateful regex flags (`/g`, `/y`) because `lastIndex` mutates across calls.
      const lastSlash = expr.text.lastIndexOf("/");
      const flags = lastSlash >= 0 ? expr.text.slice(lastSlash + 1) : "";
      return !flags.includes("g") && !flags.includes("y");
    }
    if (
      expr.kind === ts.SyntaxKind.TrueKeyword ||
      expr.kind === ts.SyntaxKind.FalseKeyword ||
      expr.kind === ts.SyntaxKind.NullKeyword ||
      (ts.isIdentifier(expr) && expr.text === "undefined")
    ) {
      return true;
    }
    if (ts.isParenthesizedExpression(expr)) return isPurePrimitiveConstExpr(expr.expression);
    if (ts.isPrefixUnaryExpression(expr)) {
      return (
        (expr.operator === ts.SyntaxKind.MinusToken ||
          expr.operator === ts.SyntaxKind.PlusToken ||
          expr.operator === ts.SyntaxKind.TildeToken ||
          expr.operator === ts.SyntaxKind.ExclamationToken) &&
        isPurePrimitiveConstExpr(expr.operand)
      );
    }
    if (ts.isBinaryExpression(expr)) {
      const op = expr.operatorToken.kind;
      const pureOp =
        op === ts.SyntaxKind.PlusToken ||
        op === ts.SyntaxKind.MinusToken ||
        op === ts.SyntaxKind.AsteriskToken ||
        op === ts.SyntaxKind.SlashToken ||
        op === ts.SyntaxKind.PercentToken ||
        op === ts.SyntaxKind.AsteriskAsteriskToken ||
        op === ts.SyntaxKind.LessThanLessThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken ||
        op === ts.SyntaxKind.BarToken ||
        op === ts.SyntaxKind.AmpersandToken ||
        op === ts.SyntaxKind.CaretToken;
      return pureOp && isPurePrimitiveConstExpr(expr.left) && isPurePrimitiveConstExpr(expr.right);
    }
    return false;
  };

  const isPureConstSetInit = (expr: ts.Expression): boolean => {
    if (!ts.isNewExpression(expr) || !ts.isIdentifier(expr.expression) || expr.expression.text !== "Set") {
      return false;
    }
    const args = expr.arguments ?? [];
    if (args.length === 0) return true;
    if (args.length !== 1 || !ts.isArrayLiteralExpression(args[0]!)) return false;
    return args[0]!.elements.every((el) => !ts.isSpreadElement(el) && isPurePrimitiveConstExpr(el));
  };

  const isReadOnlySetUsageInFile = (name: string, declIdent: ts.Identifier, baseSf: ts.SourceFile): boolean => {
    let ok = true;
    const walk = (n: ts.Node): void => {
      if (!ok) return;
      if (ts.isIdentifier(n) && n !== declIdent && n.text === name) {
        const p = n.parent;
        if (!p) { ok = false; return; }
        // Ignore non-reference property/decl positions.
        if (
          (ts.isPropertyAccessExpression(p) && p.name === n) ||
          (ts.isPropertyAssignment(p) && p.name === n) ||
          (ts.isPropertyDeclaration(p) && p.name === n) ||
          (ts.isMethodDeclaration(p) && p.name === n) ||
          (ts.isVariableDeclaration(p) && p.name === n) ||
          (ts.isParameter(p) && p.name === n)
        ) {
          return;
        }
        if (ts.isPropertyAccessExpression(p) && p.expression === n) {
          const prop = p.name.text;
          if (prop === "has" && p.parent && ts.isCallExpression(p.parent) && p.parent.expression === p) return;
          if (
            prop === "size" &&
            !(p.parent && ts.isBinaryExpression(p.parent) && p.parent.left === p) &&
            !(p.parent && (ts.isPrefixUnaryExpression(p.parent) || ts.isPostfixUnaryExpression(p.parent)))
          ) {
            return;
          }
        }
        ok = false;
        return;
      }
      ts.forEachChild(n, walk);
    };
    walk(baseSf);
    return ok;
  };

  const getBaseBindings = (baseSf: ts.SourceFile): Map<string, BaseBinding> => {
    const cached = baseBindingsCache.get(baseSf.fileName);
    if (cached) return cached;
    const map = new Map<string, BaseBinding>();
    for (const s of baseSf.statements) {
      if (ts.isImportDeclaration(s)) {
        const spec = ts.isStringLiteral(s.moduleSpecifier) ? s.moduleSpecifier.text : "";
        const clause = s.importClause;
        if (!spec || !clause) continue;
        if (clause.name) {
          map.set(clause.name.text, {
            kind: "import",
            importKind: "default",
            spec,
            isTypeOnly: Boolean(clause.isTypeOnly),
          });
        }
        if (clause.namedBindings) {
          if (ts.isNamespaceImport(clause.namedBindings)) {
            map.set(clause.namedBindings.name.text, {
              kind: "import",
              importKind: "namespace",
              spec,
              isTypeOnly: Boolean(clause.isTypeOnly),
            });
          } else if (ts.isNamedImports(clause.namedBindings)) {
            for (const el of clause.namedBindings.elements) {
              const local = el.name.text;
              const exportedName = el.propertyName ? el.propertyName.text : local;
              map.set(local, {
                kind: "import",
                importKind: "named",
                spec,
                exportedName,
                isTypeOnly: Boolean(clause.isTypeOnly || el.isTypeOnly),
              });
            }
          }
        }
      } else if (ts.isVariableStatement(s)) {
        const isExp = hasModifier(s, ts.SyntaxKind.ExportKeyword);
        const isConst = Boolean(s.declarationList.flags & ts.NodeFlags.Const);
        for (const decl of s.declarationList.declarations) {
          const names = new Set<string>();
          collectBoundNames(decl.name, names);
          if (!isConst) {
            for (const n of names) map.set(n, { kind: "mutable-binding" });
          } else if (isExp && ts.isIdentifier(decl.name)) {
            map.set(decl.name.text, { kind: "exported-value", exportedName: decl.name.text });
          } else if (
            ts.isIdentifier(decl.name) &&
            decl.initializer &&
            (isPurePrimitiveConstExpr(decl.initializer) ||
              (isPureConstSetInit(decl.initializer) && isReadOnlySetUsageInFile(decl.name.text, decl.name, baseSf)))
          ) {
            map.set(decl.name.text, { kind: "pure-local-const", initText: decl.initializer.getText(baseSf) });
          } else {
            for (const n of names) map.set(n, { kind: "non-exported" });
          }
        }
      } else if (
        (ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s) || ts.isEnumDeclaration(s)) &&
        s.name
      ) {
        if (hasModifier(s, ts.SyntaxKind.ExportKeyword)) {
          map.set(s.name.text, {
            kind: "exported-value",
            exportedName: s.name.text,
            isDefault: hasModifier(s, ts.SyntaxKind.DefaultKeyword),
          });
        } else {
          map.set(s.name.text, { kind: "non-exported" });
        }
      } else if (ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s)) {
        if (hasModifier(s, ts.SyntaxKind.ExportKeyword)) {
          map.set(s.name.text, { kind: "exported-type", exportedName: s.name.text });
        } else {
          map.set(s.name.text, { kind: "non-exported" });
        }
      }
    }
    baseBindingsCache.set(baseSf.fileName, map);
    return map;
  };

  const reResolveModuleSpec = (fromDir: string, spec: string): string => {
    if (!isRelativeSpecifier(spec)) return spec;
    const absTarget = resolve(fromDir, spec);
    let rel = relative(rootDir, absTarget).split(sep).join("/");
    if (!rel.startsWith(".")) rel = `./${rel}`;
    return rel;
  };

  const specToBaseFile = (baseFilePath: string): string => {
    const absBase = resolve(baseFilePath).replace(/\.[cm]?tsx?$/i, "");
    let rel = relative(rootDir, absBase).split(sep).join("/");
    if (!rel.startsWith(".")) rel = `./${rel}`;
    return rel;
  };

  const freshBaseAlias = (origName: string): string => {
    for (;;) {
      const cand = `__reproof_base_${++baseAliasCounter}_${origName}`;
      if (!usedBaseAliases.has(cand) && !sf.text.includes(cand)) {
        usedBaseAliases.add(cand);
        return cand;
      }
    }
  };

  const resolveBaseSymbol = (
    baseSf: ts.SourceFile,
    origName: string,
    usage: "value" | "type",
    failNode: ts.Node,
    ownerLabel: string,
  ): string => {
    const binding = getBaseBindings(baseSf).get(origName);
    if (!binding) {
      fail(
        failNode,
        usage === "value"
          ? `inherited ${ownerLabel} from '${baseSf.fileName}' references non-local symbol '${origName}'`
          : `inherited ${ownerLabel} from '${baseSf.fileName}' references type '${origName}' not in scope`,
      );
    }
    if (binding.kind === "mutable-binding") {
      fail(
        failNode,
        `inherited ${ownerLabel} from '${baseSf.fileName}' references mutable base-module binding '${origName}'`,
      );
    }
    if (binding.kind === "non-exported") {
      fail(
        failNode,
        `inherited ${ownerLabel} from '${baseSf.fileName}' references non-exported base-module symbol '${origName}'`,
      );
    }
    if (usage === "value") {
      if (binding.kind === "exported-type" || (binding.kind === "import" && binding.isTypeOnly)) {
        fail(
          failNode,
          `inherited ${ownerLabel} from '${baseSf.fileName}' references type-only symbol '${origName}' in value position`,
        );
      }
    } else if (binding.kind === "pure-local-const") {
      fail(
        failNode,
        `inherited ${ownerLabel} from '${baseSf.fileName}' references value-only constant '${origName}' in type position`,
      );
    }
    const key = `${baseSf.fileName}::${origName}`;
    const existing = baseAliasByKey.get(key);
    if (existing) {
      if (usage === "value" && existing.isTypeOnly) existing.isTypeOnly = false;
      return existing.alias;
    }
    const alias = freshBaseAlias(origName);
    let synth: SynthesizedBaseDecl;
    if (binding.kind === "import") {
      synth = {
        alias,
        kind: "import",
        importKind: binding.importKind,
        spec: reResolveModuleSpec(dirname(resolve(baseSf.fileName)), binding.spec),
        exportedName: binding.exportedName,
        isTypeOnly: usage === "type" || binding.isTypeOnly,
      };
    } else if (binding.kind === "exported-type" || binding.kind === "exported-value") {
      synth = {
        alias,
        kind: "import",
        importKind: binding.kind === "exported-value" && binding.isDefault ? "default" : "named",
        spec: specToBaseFile(baseSf.fileName),
        exportedName: binding.exportedName,
        isTypeOnly: usage === "type" || binding.kind === "exported-type",
      };
    } else {
      synth = {
        alias,
        kind: "const",
        initText: binding.initText,
      };
    }
    baseAliasByKey.set(key, synth);
    synthesizedBaseDecls.push(synth);
    return alias;
  };

  const applySpanReplacements = (
    raw: string,
    reps: Array<{ from: number; to: number; text: string }>,
  ): string => {
    if (reps.length === 0) return raw;
    reps.sort((a, b) => a.from - b.from);
    let out = "";
    let cursor = 0;
    for (const r of reps) {
      if (r.from < cursor) continue;
      out += raw.slice(cursor, r.from) + r.text;
      cursor = r.to;
    }
    return out + raw.slice(cursor);
  };

  const needsTypeParens = (node: ts.TypeNode): boolean =>
    ts.isUnionTypeNode(node) ||
    ts.isIntersectionTypeNode(node) ||
    ts.isFunctionTypeNode(node) ||
    ts.isConstructorTypeNode(node) ||
    ts.isConditionalTypeNode(node);

  const rewriteTypeNodeWithBase = (
    typeNode: ts.Node,
    ownerSf: ts.SourceFile,
    allowedTypeParams: ReadonlySet<string>,
    baseTypeSubst: ReadonlyMap<string, TypeSubstEntry> | undefined,
    failNode: ts.Node,
    ownerLabel: string,
    subclassTypeParamNames: ReadonlySet<string> = new Set(),
    fromSubclass = ownerSf === sf,
    depth = 0,
  ): string => {
    if (depth > 16) {
      fail(failNode, `inherited ${ownerLabel} has cyclic generic type substitution`);
    }
    const ownerBaseBindings = ownerSf !== sf ? getBaseBindings(ownerSf) : undefined;
    const start = typeNode.getStart(ownerSf);
    const raw = ownerSf.text.slice(start, typeNode.getEnd());
    const reps: Array<{ from: number; to: number; text: string }> = [];
    const walk = (n: ts.Node, typeBound: ReadonlySet<string>): void => {
      if (ts.isFunctionTypeNode(n) || ts.isConstructorTypeNode(n) || ts.isMethodSignature(n)) {
        const nextBound = n.typeParameters?.length
          ? new Set([...typeBound, ...n.typeParameters.map((tp) => tp.name.text)])
          : typeBound;
        ts.forEachChild(n, (c) => walk(c, nextBound));
        return;
      }
      if (ts.isMappedTypeNode(n)) {
        const nextBound = new Set([...typeBound, n.typeParameter.name.text]);
        ts.forEachChild(n, (c) => walk(c, nextBound));
        return;
      }
      if (ts.isConditionalTypeNode(n)) {
        const inferred = new Set<string>(typeBound);
        const scanInfer = (x: ts.Node): void => {
          if (ts.isInferTypeNode(x)) inferred.add(x.typeParameter.name.text);
          ts.forEachChild(x, scanInfer);
        };
        scanInfer(n.extendsType);
        walk(n.checkType, typeBound);
        walk(n.extendsType, typeBound);
        walk(n.trueType, inferred);
        walk(n.falseType, typeBound);
        return;
      }
      if (ts.isTypeReferenceNode(n)) {
        let base: ts.EntityName = n.typeName;
        while (ts.isQualifiedName(base)) base = base.left;
        const tName = base.text;
        if (!typeBound.has(tName)) {
          const subst = baseTypeSubst?.get(tName);
          if (subst) {
            const rawSubst = rewriteTypeNodeWithBase(
              subst.node,
              subst.sf,
              subst.fromSubclass ? subclassTypeParamNames : new Set(),
              subst.subst,
              failNode,
              ownerLabel,
              subclassTypeParamNames,
              subst.fromSubclass,
              depth + 1,
            );
            const substText = needsTypeParens(subst.node) ? `(${rawSubst})` : rawSubst;
            reps.push({ from: base.getStart(ownerSf) - start, to: base.getEnd() - start, text: substText });
          } else if (ownerSf !== sf && (!BUILTIN_TYPE_NAMES.has(tName) || ownerBaseBindings?.has(tName))) {
            const alias = resolveBaseSymbol(ownerSf, tName, "type", failNode, ownerLabel);
            reps.push({ from: base.getStart(ownerSf) - start, to: base.getEnd() - start, text: alias });
          } else if (ownerSf === sf && !fromSubclass && subclassTypeParamNames.has(tName)) {
            fail(
              failNode,
              `inherited ${ownerLabel} references type '${tName}' shadowed by subclass type parameter`,
            );
          }
        }
        if (n.typeArguments) {
          for (const arg of n.typeArguments) walk(arg, typeBound);
        }
        return;
      }
      if (ts.isTypeQueryNode(n) && ownerSf !== sf) {
        let base: ts.EntityName = n.exprName;
        while (ts.isQualifiedName(base)) base = base.left;
        const vName = base.text;
        if (!BUILTIN_VALUE_NAMES.has(vName) || ownerBaseBindings?.has(vName)) {
          const alias = resolveBaseSymbol(ownerSf, vName, "value", failNode, ownerLabel);
          reps.push({ from: base.getStart(ownerSf) - start, to: base.getEnd() - start, text: alias });
        }
        return;
      }
      ts.forEachChild(n, (c) => walk(c, typeBound));
    };
    walk(typeNode, allowedTypeParams);
    return applySpanReplacements(raw, reps);
  };

  const collectCrossFileExprRewrites = (
    root: ts.Node,
    ownerSf: ts.SourceFile,
    initialBound: ReadonlySet<string>,
    initialTypeBound: ReadonlySet<string>,
    baseTypeSubst: ReadonlyMap<string, TypeSubstEntry> | undefined,
    failNode: ts.Node,
    ownerLabel: string,
    outMap: Map<ts.Node, string>,
    subclassTypeParamNames: ReadonlySet<string> = new Set(),
    fromSubclass = ownerSf === sf,
  ): void => {
    const rewriteCrossFile = ownerSf !== sf;
    const ownerBaseBindings = rewriteCrossFile ? getBaseBindings(ownerSf) : undefined;
    const isNonRefIdent = (n: ts.Identifier): boolean => {
      const p = n.parent;
      if (!p) return false;
      if (ts.isPropertyAccessExpression(p) && p.name === n) return true;
      if (ts.isPropertyAssignment(p) && p.name === n) return true;
      if (ts.isPropertySignature(p) && p.name === n) return true;
      if (ts.isMethodSignature(p) && p.name === n) return true;
      if (ts.isMethodDeclaration(p) && p.name === n) return true;
      if (ts.isGetAccessorDeclaration(p) && p.name === n) return true;
      if (ts.isSetAccessorDeclaration(p) && p.name === n) return true;
      if (ts.isPropertyDeclaration(p) && p.name === n) return true;
      if (ts.isVariableDeclaration(p) && p.name === n) return true;
      if (ts.isParameter(p) && p.name === n) return true;
      if ((ts.isFunctionDeclaration(p) || ts.isFunctionExpression(p)) && p.name === n) return true;
      if ((ts.isClassDeclaration(p) || ts.isClassExpression(p)) && p.name === n) return true;
      if ((ts.isInterfaceDeclaration(p) || ts.isTypeAliasDeclaration(p)) && p.name === n) return true;
      if ((ts.isEnumDeclaration(p) || ts.isEnumMember(p)) && p.name === n) return true;
      if ((ts.isTypeParameterDeclaration(p) || ts.isModuleDeclaration(p)) && p.name === n) return true;
      if (ts.isBindingElement(p) && (p.propertyName === n || p.name === n)) return true;
      if (ts.isLabeledStatement(p) && p.label === n) return true;
      if ((ts.isBreakStatement(p) || ts.isContinueStatement(p)) && p.label === n) return true;
      return false;
    };

    const collectBlockBound = (
      stmts: readonly ts.Statement[],
      valOut: Set<string>,
      typeOut: Set<string>,
    ): void => {
      for (const s of stmts) {
        if (ts.isVariableStatement(s)) {
          for (const d of s.declarationList.declarations) collectBoundNames(d.name, valOut);
        } else if (ts.isFunctionDeclaration(s) && s.name) {
          valOut.add(s.name.text);
        } else if (ts.isClassDeclaration(s) && s.name) {
          valOut.add(s.name.text);
          typeOut.add(s.name.text);
        } else if (ts.isEnumDeclaration(s)) {
          valOut.add(s.name.text);
          typeOut.add(s.name.text);
        } else if (ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s)) {
          typeOut.add(s.name.text);
        }
      }
    };

    const collectHoistedVars = (fnBody: ts.Node, out: Set<string>): void => {
      const scan = (n: ts.Node): void => {
        if (n !== fnBody && ts.isFunctionLike(n)) return;
        if (ts.isVariableStatement(n) && !(n.declarationList.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const))) {
          for (const d of n.declarationList.declarations) collectBoundNames(d.name, out);
        }
        ts.forEachChild(n, scan);
      };
      scan(fnBody);
    };

    const walkType = (n: ts.Node, typeBound: ReadonlySet<string>): void => {
      if (ts.isFunctionTypeNode(n) || ts.isConstructorTypeNode(n) || ts.isMethodSignature(n)) {
        const nextBound = n.typeParameters?.length
          ? new Set([...typeBound, ...n.typeParameters.map((tp) => tp.name.text)])
          : typeBound;
        ts.forEachChild(n, (c) => walkType(c, nextBound));
        return;
      }
      if (ts.isMappedTypeNode(n)) {
        const nextBound = new Set([...typeBound, n.typeParameter.name.text]);
        ts.forEachChild(n, (c) => walkType(c, nextBound));
        return;
      }
      if (ts.isConditionalTypeNode(n)) {
        const inferred = new Set<string>(typeBound);
        const scanInfer = (x: ts.Node): void => {
          if (ts.isInferTypeNode(x)) inferred.add(x.typeParameter.name.text);
          ts.forEachChild(x, scanInfer);
        };
        scanInfer(n.extendsType);
        walkType(n.checkType, typeBound);
        walkType(n.extendsType, typeBound);
        walkType(n.trueType, inferred);
        walkType(n.falseType, typeBound);
        return;
      }
      if (ts.isTypeReferenceNode(n)) {
        let base: ts.EntityName = n.typeName;
        while (ts.isQualifiedName(base)) base = base.left;
        const tName = base.text;
        if (!typeBound.has(tName)) {
          const subst = baseTypeSubst?.get(tName);
          if (subst) {
            const rawSubst = rewriteTypeNodeWithBase(
              subst.node,
              subst.sf,
              subst.fromSubclass ? subclassTypeParamNames : new Set(),
              subst.subst,
              failNode,
              ownerLabel,
              subclassTypeParamNames,
              subst.fromSubclass,
              1,
            );
            outMap.set(base, needsTypeParens(subst.node) ? `(${rawSubst})` : rawSubst);
          } else if (rewriteCrossFile && (!BUILTIN_TYPE_NAMES.has(tName) || ownerBaseBindings?.has(tName))) {
            const alias = resolveBaseSymbol(ownerSf, tName, "type", failNode, ownerLabel);
            outMap.set(base, alias);
          } else if (!rewriteCrossFile && !fromSubclass && subclassTypeParamNames.has(tName)) {
            fail(
              failNode,
              `inherited ${ownerLabel} references type '${tName}' shadowed by subclass type parameter`,
            );
          }
        }
        if (n.typeArguments) {
          for (const arg of n.typeArguments) walkType(arg, typeBound);
        }
        return;
      }
      if (ts.isTypeQueryNode(n) && rewriteCrossFile) {
        let base: ts.EntityName = n.exprName;
        while (ts.isQualifiedName(base)) base = base.left;
        const vName = base.text;
        if (!BUILTIN_VALUE_NAMES.has(vName) || ownerBaseBindings?.has(vName)) {
          const alias = resolveBaseSymbol(ownerSf, vName, "value", failNode, ownerLabel);
          outMap.set(base, alias);
        }
        return;
      }
      ts.forEachChild(n, (c) => walkType(c, typeBound));
    };

    const walk = (n: ts.Node, bound: ReadonlySet<string>, typeBound: ReadonlySet<string>): void => {
      if (ts.isTypeNode(n)) {
        walkType(n, typeBound);
        return;
      }
      if (rewriteCrossFile && ts.isShorthandPropertyAssignment(n)) {
        const id = n.name.text;
        if (!bound.has(id) && (!BUILTIN_VALUE_NAMES.has(id) || ownerBaseBindings?.has(id))) {
          const alias = resolveBaseSymbol(ownerSf, id, "value", failNode, ownerLabel);
          outMap.set(n, `${id}: ${alias}`);
        }
        if (n.objectAssignmentInitializer) walk(n.objectAssignmentInitializer, bound, typeBound);
        return;
      }
      if (rewriteCrossFile && ts.isIdentifier(n)) {
        if (!bound.has(n.text) && (!BUILTIN_VALUE_NAMES.has(n.text) || ownerBaseBindings?.has(n.text)) && !isNonRefIdent(n)) {
          const alias = resolveBaseSymbol(ownerSf, n.text, "value", failNode, ownerLabel);
          outMap.set(n, alias);
        }
        return;
      }
      if (ts.isBlock(n)) {
        const next = new Set(bound);
        const nextTypes = new Set(typeBound);
        collectBlockBound(n.statements, next, nextTypes);
        for (const s of n.statements) walk(s, next, nextTypes);
        return;
      }
      if (ts.isCaseBlock(n)) {
        const next = new Set(bound);
        const nextTypes = new Set(typeBound);
        for (const clause of n.clauses) collectBlockBound(clause.statements, next, nextTypes);
        ts.forEachChild(n, (c) => walk(c, next, nextTypes));
        return;
      }
      if (ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n)) {
        const next = new Set(bound);
        if (n.initializer && ts.isVariableDeclarationList(n.initializer)) {
          for (const d of n.initializer.declarations) collectBoundNames(d.name, next);
        }
        ts.forEachChild(n, (c) => walk(c, next, typeBound));
        return;
      }
      if (ts.isCatchClause(n)) {
        const next = new Set(bound);
        if (n.variableDeclaration) collectBoundNames(n.variableDeclaration.name, next);
        ts.forEachChild(n, (c) => walk(c, next, typeBound));
        return;
      }
      if (ts.isFunctionLike(n)) {
        const next = new Set(bound);
        const nextTypeBound = n.typeParameters?.length
          ? new Set([...typeBound, ...n.typeParameters.map((tp) => tp.name.text)])
          : typeBound;
        if (
          (ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n)) &&
          n.name &&
          ts.isIdentifier(n.name)
        ) {
          next.add(n.name.text);
        }
        for (const p of n.parameters) collectBoundNames(p.name, next);
        if ("body" in n && n.body) collectHoistedVars(n.body, next);
        ts.forEachChild(n, (c) => walk(c, next, nextTypeBound));
        return;
      }
      ts.forEachChild(n, (c) => walk(c, bound, typeBound));
    };

    const startBound = new Set(initialBound);
    collectHoistedVars(root, startBound);
    walk(root, startBound, initialTypeBound);
  };

  const referencesTypeParam = (root: ts.Node, forbidden: ReadonlySet<string>, shadowed: ReadonlySet<string>): ts.Node | undefined => {
    if (forbidden.size === 0) return undefined;
    let hit: ts.Node | undefined;
    const walk = (n: ts.Node): void => {
      if (hit) return;
      if (ts.isTypeReferenceNode(n)) {
        let base: ts.EntityName = n.typeName;
        while (ts.isQualifiedName(base)) base = base.left;
        if (forbidden.has(base.text) && !shadowed.has(base.text)) {
          hit = n;
          return;
        }
      }
      ts.forEachChild(n, walk);
    };
    walk(root);
    return hit;
  };

  const resolveBaseClassDecl = (
    baseName: string,
    env: ModuleTypeEnv,
    visited: Set<string>,
  ): { cls: ts.ClassDeclaration; env: ModuleTypeEnv } | undefined => {
    const key = `${env.sf.fileName}:${baseName}`;
    if (visited.has(key)) return undefined;
    visited.add(key);
    const localCls = env.classes.get(baseName);
    if (localCls) {
      if (isDeclFilePath(env.sf.fileName) || hasModifier(localCls, ts.SyntaxKind.DeclareKeyword)) return undefined;
      return { cls: localCls, env };
    }
    const imp = env.importedFrom.get(baseName) ?? env.reexports.get(baseName);
    if (imp) {
      const ext = typeLoader.loadModule(env.dir, imp.spec);
      if (ext) return resolveBaseClassDecl(imp.exportedName, ext, visited);
    }
    for (const spec of env.starReexports) {
      const ext = typeLoader.loadModule(env.dir, spec);
      if (!ext) continue;
      const found = resolveBaseClassDecl(baseName, ext, visited);
      if (found) return found;
    }
    return undefined;
  };

  const resolveSuperclassChain = (
    clsStmt: ts.ClassDeclaration,
  ): Array<{
    cls: ts.ClassDeclaration;
    env: ModuleTypeEnv;
    depth: number;
    unboundTypeParams: Set<string>;
    typeSubst: Map<string, TypeSubstEntry>;
  }> => {
    const chain: Array<{
      cls: ts.ClassDeclaration;
      env: ModuleTypeEnv;
      depth: number;
      unboundTypeParams: Set<string>;
      typeSubst: Map<string, TypeSubstEntry>;
    }> = [];
    const visited = new Set<string>([`${rootTypeEnv.sf.fileName}:${clsStmt.name?.text ?? ""}`]);
    let curCls: ts.ClassDeclaration = clsStmt;
    let curEnv: ModuleTypeEnv = rootTypeEnv;
    // Subclass type parameters are lifted onto emitted isolated state & functions, so depth 0 has no unbound params.
    let curUnboundTps: ReadonlySet<string> = new Set();
    let curTypeSubst: ReadonlyMap<string, TypeSubstEntry> = new Map();
    for (let depth = 1; depth <= 16; depth++) {
      const extClause = curCls.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword);
      if (!extClause || extClause.types.length !== 1) break;
      const heritageType = extClause.types[0]!;
      const expr = heritageType.expression;
      if (!ts.isIdentifier(expr)) break;
      const hit = resolveBaseClassDecl(expr.text, curEnv, visited);
      if (!hit) break;
      const baseTps = hit.cls.typeParameters ?? [];
      const passedArgs = heritageType.typeArguments ?? [];
      const unboundTypeParams = new Set<string>();
      const typeSubst = new Map<string, TypeSubstEntry>();
      const isFromSubclass = depth === 1;
      for (let i = 0; i < baseTps.length; i++) {
        const tp = baseTps[i]!;
        const arg = passedArgs[i];
        if (arg) {
          if (curUnboundTps.size > 0 && referencesTypeParam(arg, curUnboundTps, new Set())) {
            unboundTypeParams.add(tp.name.text);
          } else if (
            ts.isTypeReferenceNode(arg) &&
            ts.isIdentifier(arg.typeName) &&
            curTypeSubst.has(arg.typeName.text) &&
            !arg.typeArguments?.length
          ) {
            typeSubst.set(tp.name.text, curTypeSubst.get(arg.typeName.text)!);
          } else {
            typeSubst.set(tp.name.text, {
              node: arg,
              sf: curEnv.sf,
              fromSubclass: isFromSubclass,
              subst: curTypeSubst.size > 0 ? curTypeSubst : undefined,
            });
          }
        } else if (tp.default) {
          const unresolved = new Set([...unboundTypeParams, ...baseTps.slice(i).map((x) => x.name.text)]);
          if (referencesTypeParam(tp.default, unresolved, new Set())) {
            unboundTypeParams.add(tp.name.text);
          } else {
            typeSubst.set(tp.name.text, {
              node: tp.default,
              sf: hit.env.sf,
              fromSubclass: false,
              subst: typeSubst.size > 0 ? new Map(typeSubst) : undefined,
            });
          }
        } else {
          unboundTypeParams.add(tp.name.text);
        }
      }
      chain.push({ cls: hit.cls, env: hit.env, depth, unboundTypeParams, typeSubst });
      curCls = hit.cls;
      curEnv = hit.env;
      curUnboundTps = unboundTypeParams;
      curTypeSubst = typeSubst;
    }
    return chain;
  };

  const classes = new Map<string, ClassInfo>();
  const topLevelFnNames = new Set<string>();
  const declsByName = new Map<string, ts.Node[]>();
  const addDecl = (name: string, node: ts.Node): void => {
    const arr = declsByName.get(name);
    if (arr) arr.push(node);
    else declsByName.set(name, [node]);
  };

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) {
      topLevelFnNames.add(stmt.name.text);
      addDecl(stmt.name.text, stmt);
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name)) {
          topLevelFnNames.add(d.name.text);
          addDecl(d.name.text, d);
        }
      }
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isTypeAliasDeclaration(stmt)) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isInterfaceDeclaration(stmt)) {
      addDecl(stmt.name.text, stmt);
    }
  }

  // Compute transitive reachability from `entryName` so unreachable classes
  // (e.g. generic or `extends` classes elsewhere in the file) are skipped
  // instead of failing eagerly.
  const reachableNames = new Set<string>();
  const queue: string[] = [entryName];
  const dunderIdx = entryName.indexOf("__");
  if (dunderIdx > 0) {
    const clsPrefix = entryName.slice(0, dunderIdx);
    if (declsByName.has(clsPrefix)) queue.push(clsPrefix);
  }
  if (!topLevelFnNames.has(entryName)) {
    for (const stmt of sf.statements) {
      if (!ts.isClassDeclaration(stmt) || !stmt.name) continue;
      const hasEntryMember = stmt.members.some(
        (m) =>
          (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m)) &&
          !hasModifier(m, ts.SyntaxKind.StaticKeyword) &&
          memberNameText(m.name) === entryName,
      );
      if (hasEntryMember) queue.push(stmt.name.text);
    }
  }
  while (queue.length > 0) {
    const name = queue.pop()!;
    if (reachableNames.has(name)) continue;
    reachableNames.add(name);
    for (const node of declsByName.get(name) ?? []) {
      if (
        ts.isClassDeclaration(node) &&
        node.name &&
        (Boolean(node.typeParameters?.length) ||
          Boolean(node.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)))
      ) {
        const clsName = node.name.text;
        const targetMemberName = entryName.startsWith(`${clsName}__`)
          ? entryName.slice(clsName.length + 2)
          : !topLevelFnNames.has(entryName)
            ? entryName
            : undefined;
        if (targetMemberName) {
          // Isolated mode: do NOT mark the superclass in `extends Base` or unrelated
          // sibling methods' dependencies as reachable; walk only the target member.
          for (const m of node.members) {
            if (
              (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m) || ts.isPropertyDeclaration(m)) &&
              memberNameText(m.name) === targetMemberName
            ) {
              for (const ref of collectReferencedIds(m)) {
                if (declsByName.has(ref) && !reachableNames.has(ref)) queue.push(ref);
              }
            }
          }
          continue;
        }
      }
      for (const ref of collectReferencedIds(node)) {
        if (declsByName.has(ref) && !reachableNames.has(ref)) queue.push(ref);
      }
    }
  }

  const typeParamsOf = (tps: ts.NodeArray<ts.TypeParameterDeclaration> | undefined): { text: string; names: Set<string> } => {
    if (!tps || tps.length === 0) return { text: "", names: new Set() };
    return {
      text: `<${tps.map((tp) => tp.getText(sf)).join(", ")}>`,
      names: new Set(tps.map((tp) => tp.name.text)),
    };
  };

  const BUILTIN_ERROR_BASES = new Set(["Error", "TypeError", "RangeError", "SyntaxError"]);
  const isErrorSubclassDecl = (
    clsDecl: ts.ClassDeclaration,
    clsEnv: ModuleTypeEnv,
    seen = new Set<string>(),
  ): boolean => {
    const ext = clsDecl.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword);
    if (!ext || ext.types.length !== 1) return false;
    const baseExpr = ext.types[0]!.expression;
    if (!ts.isIdentifier(baseExpr)) return false;
    const baseName = baseExpr.text;
    const key = `${clsEnv.sf.fileName}:${clsDecl.name?.text ?? ""}`;
    if (seen.has(key)) return false;
    const nextSeen = new Set(seen);
    nextSeen.add(key);
    const localBase = clsEnv.classes.get(baseName);
    if (localBase) return isErrorSubclassDecl(localBase, clsEnv, nextSeen);
    const imp = clsEnv.importedFrom.get(baseName);
    if (imp) {
      const targetEnv = typeLoader.loadModule(clsEnv.dir, imp.spec);
      if (!targetEnv) return false;
      const targetLocal = targetEnv.localExports.get(imp.exportedName) ?? imp.exportedName;
      const targetCls = targetEnv.classes.get(targetLocal);
      if (targetCls) return isErrorSubclassDecl(targetCls, targetEnv, nextSeen);
      return false;
    }
    if (clsEnv.varDecls.has(baseName) || clsEnv.functions.has(baseName)) return false;
    return BUILTIN_ERROR_BASES.has(baseName);
  };

  const preservedErrorClasses = new Set<string>();
  for (const stmt of sf.statements) {
    if (!ts.isClassDeclaration(stmt)) continue;
    if (!stmt.name) continue;
    const clsName = stmt.name.text;
    const isErrSub = isErrorSubclassDecl(stmt, rootTypeEnv);
    if (!reachableNames.has(clsName)) {
      if (isErrSub) preservedErrorClasses.add(clsName);
      else skippedClasses.set(clsName, classSkipReason(stmt));
      continue;
    }
    const hasExtends = Boolean(stmt.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword));
    const classTypeParamNames = new Set((stmt.typeParameters ?? []).map((tp) => tp.name.text));
    const hasClassTypeParams = classTypeParamNames.size > 0;
    const isolatedMode = hasExtends || hasClassTypeParams;

    let isolatedTarget: string | undefined;
    if (isolatedMode) {
      if (entryName.startsWith(`${clsName}__`)) {
        isolatedTarget = entryName.slice(clsName.length + 2);
      } else if (!topLevelFnNames.has(entryName)) {
        const hasBareMember = stmt.members.some(
          (m) =>
            (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m)) &&
            !hasModifier(m, ts.SyntaxKind.StaticKeyword) &&
            memberNameText(m.name) === entryName,
        );
        if (hasBareMember) isolatedTarget = entryName;
      }
      if (!isolatedTarget) {
        if (isErrSub && !hasClassTypeParams) {
          // Preserve Error subclasses verbatim so translate.ts validates and models them natively.
          preservedErrorClasses.add(clsName);
          continue;
        }
        if (hasClassTypeParams) fail(stmt, "generic classes are not supported in the reproof subset");
        fail(stmt, "class 'extends' inheritance is not supported in the reproof subset");
      }
    }

    const allProps: FieldInfo[] = [];
    const ctorParams: { name: string; typeText: string; isParamProp: boolean }[] = [];
    let ctorBody: ts.Block | undefined;
    const methods = new Map<string, MethodInfo>();
    const staticMethods = new Map<string, MethodInfo>();
    const getters = new Map<string, MethodInfo>();

    const ctorPrelude: string[] = [];
    const bodyfulMethodNames = new Set<string>();
    for (const member of stmt.members) {
      if (ts.isMethodDeclaration(member) && member.body) {
        const mName = memberNameText(member.name);
        if (mName) bodyfulMethodNames.add(mName);
      }
    }
    const bodyHasValueReturn = (block: ts.Block): boolean => {
      let found = false;
      const scan = (n: ts.Node): void => {
        if (found) return;
        if (ts.isFunctionLike(n) || ts.isClassLike(n)) return;
        if (ts.isReturnStatement(n) && n.expression !== undefined) {
          found = true;
          return;
        }
        ts.forEachChild(n, scan);
      };
      for (const st of block.statements) scan(st);
      return found;
    };
    for (const member of stmt.members) {
      if (ts.isConstructorDeclaration(member)) {
        for (let pi = 0; pi < member.parameters.length; pi++) {
          const p = member.parameters[pi]!;
          const pTypeText = p.type ? p.type.getText(sf) : "unknown";
          if (!ts.isIdentifier(p.name)) {
            const synName = `__ctorParam${pi}`;
            ctorParams.push({ name: synName, typeText: pTypeText, isParamProp: false });
            ctorPrelude.push(`  const ${p.name.getText(sf)} = ${synName};`);
            continue;
          }
          const paramProp = isParamProp(p);
          ctorParams.push({ name: p.name.text, typeText: pTypeText, isParamProp: paramProp });
          if (paramProp) {
            allProps.push({
              name: p.name.text,
              typeText: pTypeText,
              typeNode: p.type,
              fromCtorParam: true,
              isReadonly: hasModifier(p, ts.SyntaxKind.ReadonlyKeyword),
              isOptional: Boolean(p.questionToken),
              node: p,
              sf,
              definingDepth: 0,
            });
          }
        }
        ctorBody = member.body;
      } else if (ts.isPropertyDeclaration(member)) {
        if (hasModifier(member, ts.SyntaxKind.StaticKeyword)) continue;
        if (isolatedMode && hasModifier(member, ts.SyntaxKind.DeclareKeyword)) continue;
        const propName = memberNameText(member.name);
        if (!propName) {
          if (isolatedMode) continue;
          fail(member, "computed class property names are not supported");
        }
        if (member.initializer && ts.isArrowFunction(member.initializer)) {
          const arrow = member.initializer;
          const isVoid = arrow.type?.kind === ts.SyntaxKind.VoidKeyword;
          const tp = typeParamsOf(arrow.typeParameters);
          methods.set(propName, {
            name: propName,
            isGetter: false,
            isStatic: false,
            isAsync: hasModifier(arrow, ts.SyntaxKind.AsyncKeyword),
            isVoid,
            mutates: false,
            typeParamsText: tp.text,
            typeParamNames: tp.names,
            paramsText: arrow.parameters.map((p) => p.getText(sf)).join(", "),
            paramNodes: arrow.parameters,
            returnTypeText: arrow.type ? arrow.type.getText(sf) : "",
            body: arrow.body,
            node: member,
            sf,
            definingDepth: 0,
          });
          continue;
        }
        const initText = member.initializer?.getText(sf);
        const typeText = member.type?.getText(sf) ?? (member.initializer ? inferFieldTypeFromInit(member.initializer, sf) : "unknown") ?? "unknown";
        allProps.push({
          name: propName,
          typeText,
          typeNode: member.type,
          initText,
          fromCtorParam: false,
          isReadonly: hasModifier(member, ts.SyntaxKind.ReadonlyKeyword),
          isOptional: Boolean(member.questionToken),
          node: member,
          sf,
          definingDepth: 0,
        });
      } else if (ts.isMethodDeclaration(member)) {
        const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
        const mName = memberNameText(member.name);
        if (!mName) {
          if (isolatedMode) continue;
          fail(member, "computed method names are not supported");
        }
        if (!member.body) {
          // Skip TypeScript overload signatures when an implementation exists or in isolated mode.
          if (isolatedMode || bodyfulMethodNames.has(mName)) continue;
          fail(member, `method '${mName}' has no body`);
        }
        const isVoid = member.type
          ? member.type.kind === ts.SyntaxKind.VoidKeyword
          : !bodyHasValueReturn(member.body);
        const tp = typeParamsOf(member.typeParameters);
        const info: MethodInfo = {
          name: mName,
          isGetter: false,
          isStatic,
          isAsync: hasModifier(member, ts.SyntaxKind.AsyncKeyword),
          isVoid,
          mutates: false,
          typeParamsText: tp.text,
          typeParamNames: tp.names,
          paramsText: member.parameters.map((p) => p.getText(sf)).join(", "),
          paramNodes: member.parameters,
          returnTypeText: member.type ? member.type.getText(sf) : (isVoid ? "void" : ""),
          body: member.body,
          node: member,
          sf,
          definingDepth: 0,
        };
        if (isStatic) staticMethods.set(mName, info);
        else methods.set(mName, info);
      } else if (ts.isGetAccessorDeclaration(member)) {
        if (hasModifier(member, ts.SyntaxKind.StaticKeyword)) continue;
        const gName = memberNameText(member.name);
        if (!gName) {
          if (isolatedMode) continue;
          fail(member, "computed getter names are not supported");
        }
        if (!member.body) {
          if (isolatedMode) continue;
          fail(member, `getter '${gName}' has no body`);
        }
        getters.set(gName, {
          name: gName,
          isGetter: true,
          isStatic: false,
          isAsync: false,
          isVoid: false,
          mutates: false,
          typeParamsText: "",
          typeParamNames: new Set(),
          paramsText: "",
          paramNodes: [],
          returnTypeText: member.type ? member.type.getText(sf) : "",
          body: member.body,
          node: member,
          sf,
          definingDepth: 0,
        });
      }
    }

    const directTarget =
      !isolatedMode && entryName.startsWith(`${clsName}__`) && !hasNewOfClass(sf, clsName)
        ? entryName.slice(clsName.length + 2)
        : undefined;
    const useDirectProjection =
      Boolean(directTarget) &&
      (methods.has(directTarget!) || getters.has(directTarget!) || staticMethods.has(directTarget!));

    if (isolatedMode || useDirectProjection) {
      // Sound isolated/projected method desugaring:
      // - For `class extends` / generic classes: resolves single-level or finite-chain
      //   non-overridden base-class fields, methods, and getters (propagating base-file
      // Sound isolated/projected method desugaring:
      // - For `class extends` / generic classes: resolves single-level or finite-chain
      //   non-overridden base-class fields, methods, getters, and `super.m(...)` / `super.g`
      //   targets at `depth > caller.definingDepth` (propagating base-file value & type
      //   imports hygienically, lifting generic subclass type parameters onto isolated
      //   state & functions, and strictly rejecting dynamic dispatch into overridden
      //   subclass members, unsound `super` forms, unresolvable external bases, mutable
      //   base `let`/`var` bindings, escaping `this`, and uninstantiated base type params).
      // - For non-`extends` directly-targeted `Cls__method` (when `new Cls(...)` is absent):
      //   projects `__self` down to only fields transitively touched along the `this.*`
      //   call graph while preserving field names in `__self` and rejecting escaping `this`.
      const projectionTarget = isolatedMode ? isolatedTarget! : directTarget!;

      const ownFieldMap = new Map(allProps.map((f) => [f.name, f]));
      const memberMinDepth = new Map<string, number>();
      const setterNames = new Set<string>();
      const callableOrAccessorNames = new Set<string>();
      for (const f of allProps) memberMinDepth.set(f.name, 0);
      for (const mName of methods.keys()) {
        memberMinDepth.set(mName, 0);
        callableOrAccessorNames.add(mName);
      }
      for (const gName of getters.keys()) {
        memberMinDepth.set(gName, 0);
        callableOrAccessorNames.add(gName);
      }
      for (const member of stmt.members) {
        if (ts.isSetAccessorDeclaration(member) && !hasModifier(member, ts.SyntaxKind.StaticKeyword)) {
          const sName = memberNameText(member.name);
          if (sName) {
            setterNames.add(sName);
            callableOrAccessorNames.add(sName);
            if (!memberMinDepth.has(sName)) memberMinDepth.set(sName, 0);
          }
        }
      }

      interface ProtoDepthEntry {
        depth: number;
        methods: Map<string, MethodInfo>;
        getters: Map<string, MethodInfo>;
        setters: Set<string>;
        abstractMethods: Set<string>;
        instanceFields: Set<string>;
      }
      const protoMembersByDepth: ProtoDepthEntry[] = [];

      if (hasExtends) {
        const superChain = resolveSuperclassChain(stmt);
        for (const { cls: baseCls, env: baseEnv, depth, unboundTypeParams, typeSubst } of superChain) {
          const baseSf = baseEnv.sf;
          const baseTpNames = unboundTypeParams.size > 0 ? unboundTypeParams : undefined;
          const baseSubst = typeSubst.size > 0 ? typeSubst : undefined;
          const protoEntry: ProtoDepthEntry = {
            depth,
            methods: new Map(),
            getters: new Map(),
            setters: new Set(),
            abstractMethods: new Set(),
            instanceFields: new Set(),
          };
          protoMembersByDepth.push(protoEntry);
          const baseTypeParamsOf = (
            tps: ts.NodeArray<ts.TypeParameterDeclaration> | undefined,
          ): { text: string; names: Set<string> } => {
            if (!tps || tps.length === 0) return { text: "", names: new Set() };
            return {
              text: `<${tps.map((tp) => tp.getText(baseSf)).join(", ")}>`,
              names: new Set(tps.map((tp) => tp.name.text)),
            };
          };
          for (const member of baseCls.members) {
            if (ts.isConstructorDeclaration(member)) {
              for (const p of member.parameters) {
                if (!ts.isIdentifier(p.name) || !isParamProp(p)) continue;
                const pName = p.name.text;
                protoEntry.instanceFields.add(pName);
                if (memberMinDepth.has(pName)) continue;
                memberMinDepth.set(pName, depth);
                const field: FieldInfo = {
                  name: pName,
                  typeText: p.type ? p.type.getText(baseSf) : "unknown",
                  typeNode: p.type,
                  fromCtorParam: true,
                  isReadonly: hasModifier(p, ts.SyntaxKind.ReadonlyKeyword),
                  isOptional: Boolean(p.questionToken),
                  node: p,
                  sf: baseSf,
                  definingDepth: depth,
                  baseTypeParamNames: baseTpNames,
                  baseTypeSubst: baseSubst,
                };
                allProps.push(field);
                ownFieldMap.set(pName, field);
              }
            } else if (ts.isPropertyDeclaration(member)) {
              if (hasModifier(member, ts.SyntaxKind.StaticKeyword) || hasModifier(member, ts.SyntaxKind.DeclareKeyword)) {
                continue;
              }
              if (ts.isPrivateIdentifier(member.name)) continue;
              const propName = memberNameText(member.name);
              if (!propName) continue;
              // Class properties (including arrow-function initializers) are own instance fields, never on prototype.
              protoEntry.instanceFields.add(propName);
              if (memberMinDepth.has(propName)) continue;
              memberMinDepth.set(propName, depth);
              if (member.initializer && ts.isArrowFunction(member.initializer)) {
                callableOrAccessorNames.add(propName);
                const arrow = member.initializer;
                const isVoid = arrow.type?.kind === ts.SyntaxKind.VoidKeyword;
                const tp = baseTypeParamsOf(arrow.typeParameters);
                methods.set(propName, {
                  name: propName,
                  isGetter: false,
                  isStatic: false,
                  isAsync: hasModifier(arrow, ts.SyntaxKind.AsyncKeyword),
                  isVoid,
                  mutates: false,
                  typeParamsText: tp.text,
                  typeParamNames: tp.names,
                  paramsText: arrow.parameters.map((p) => p.getText(baseSf)).join(", "),
                  paramNodes: arrow.parameters,
                  returnTypeText: arrow.type ? arrow.type.getText(baseSf) : "",
                  body: arrow.body,
                  node: member,
                  sf: baseSf,
                  definingDepth: depth,
                  baseTypeParamNames: baseTpNames,
                  baseTypeSubst: baseSubst,
                });
                continue;
              }
              const initText = member.initializer?.getText(baseSf);
              const typeText =
                member.type?.getText(baseSf) ??
                (member.initializer ? inferFieldTypeFromInit(member.initializer, baseSf) : "unknown") ??
                "unknown";
              const field: FieldInfo = {
                name: propName,
                typeText,
                typeNode: member.type,
                initText,
                fromCtorParam: false,
                isReadonly: hasModifier(member, ts.SyntaxKind.ReadonlyKeyword),
                isOptional: Boolean(member.questionToken),
                node: member,
                sf: baseSf,
                definingDepth: depth,
                baseTypeParamNames: baseTpNames,
                baseTypeSubst: baseSubst,
              };
              allProps.push(field);
              ownFieldMap.set(propName, field);
            } else if (ts.isMethodDeclaration(member)) {
              if (ts.isPrivateIdentifier(member.name)) continue;
              const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
              const mName = memberNameText(member.name);
              if (!mName) continue;
              if (!member.body) {
                if (!isStatic && hasModifier(member, ts.SyntaxKind.AbstractKeyword)) {
                  protoEntry.abstractMethods.add(mName);
                }
                continue;
              }
              const isVoid = member.type
                ? member.type.kind === ts.SyntaxKind.VoidKeyword
                : !bodyHasValueReturn(member.body);
              const tp = baseTypeParamsOf(member.typeParameters);
              const makeInfo = (): MethodInfo => ({
                name: mName,
                isGetter: false,
                isStatic,
                isAsync: hasModifier(member, ts.SyntaxKind.AsyncKeyword),
                isVoid,
                mutates: false,
                typeParamsText: tp.text,
                typeParamNames: new Set(tp.names),
                paramsText: member.parameters.map((p) => p.getText(baseSf)).join(", "),
                paramNodes: member.parameters,
                returnTypeText: member.type ? member.type.getText(baseSf) : (isVoid ? "void" : ""),
                body: member.body!,
                node: member,
                sf: baseSf,
                definingDepth: depth,
                baseTypeParamNames: baseTpNames,
                baseTypeSubst: baseSubst,
              });
              if (isStatic) {
                if (!staticMethods.has(mName)) staticMethods.set(mName, makeInfo());
              } else {
                callableOrAccessorNames.add(mName);
                if (!protoEntry.methods.has(mName)) protoEntry.methods.set(mName, makeInfo());
                if (!memberMinDepth.has(mName)) {
                  memberMinDepth.set(mName, depth);
                  methods.set(mName, makeInfo());
                }
              }
            } else if (ts.isSetAccessorDeclaration(member)) {
              if (hasModifier(member, ts.SyntaxKind.StaticKeyword) || ts.isPrivateIdentifier(member.name)) continue;
              const sName = memberNameText(member.name);
              if (sName) {
                protoEntry.setters.add(sName);
                setterNames.add(sName);
                callableOrAccessorNames.add(sName);
                if (!memberMinDepth.has(sName)) memberMinDepth.set(sName, depth);
              }
            } else if (ts.isGetAccessorDeclaration(member)) {
              if (hasModifier(member, ts.SyntaxKind.StaticKeyword) || ts.isPrivateIdentifier(member.name)) continue;
              const gName = memberNameText(member.name);
              if (!gName || !member.body) continue;
              callableOrAccessorNames.add(gName);
              const makeGetterInfo = (): MethodInfo => ({
                name: gName,
                isGetter: true,
                isStatic: false,
                isAsync: false,
                isVoid: false,
                mutates: false,
                typeParamsText: "",
                typeParamNames: new Set(),
                paramsText: "",
                paramNodes: [],
                returnTypeText: member.type ? member.type.getText(baseSf) : "",
                body: member.body!,
                node: member,
                sf: baseSf,
                definingDepth: depth,
                baseTypeParamNames: baseTpNames,
                baseTypeSubst: baseSubst,
              });
              if (!protoEntry.getters.has(gName)) protoEntry.getters.set(gName, makeGetterInfo());
              if (!memberMinDepth.has(gName)) {
                memberMinDepth.set(gName, depth);
                getters.set(gName, makeGetterInfo());
              }
            }
          }
        }
      }

      const resolveSuperMember = (
        prop: string,
        callerDepth: number,
      ):
        | { kind: "method"; depth: number; info: MethodInfo }
        | { kind: "getter"; depth: number; info: MethodInfo }
        | { kind: "setter-only" | "abstract" | "instance-field" | "not-found" } => {
        for (const entry of protoMembersByDepth) {
          if (entry.depth <= callerDepth) continue;
          const mHit = entry.methods.get(prop);
          if (mHit) return { kind: "method", depth: entry.depth, info: mHit };
          const gHit = entry.getters.get(prop);
          if (gHit) return { kind: "getter", depth: entry.depth, info: gHit };
          if (entry.setters.has(prop)) return { kind: "setter-only" };
          if (entry.abstractMethods.has(prop)) return { kind: "abstract" };
        }
        for (const entry of protoMembersByDepth) {
          if (entry.depth <= callerDepth) continue;
          if (entry.instanceFields.has(prop)) return { kind: "instance-field" };
        }
        return { kind: "not-found" };
      };

      type MemberRef = { kind: "method" | "getter" | "static" | "super-method" | "super-getter"; name: string };
      const startRef: MemberRef | undefined =
        methods.has(projectionTarget)
          ? { kind: "method", name: projectionTarget }
          : getters.has(projectionTarget)
            ? { kind: "getter", name: projectionTarget }
            : staticMethods.has(projectionTarget)
              ? { kind: "static", name: projectionTarget }
              : undefined;
      if (!startRef) {
        if (hasClassTypeParams) fail(stmt, "generic classes are not supported in the reproof subset");
        fail(stmt, `method '${projectionTarget}' is not declared directly on subclass '${clsName}'`);
      }

      const reachableMethods = new Map<string, MethodInfo>();
      const reachableGetters = new Map<string, MethodInfo>();
      const reachableStatics = new Map<string, MethodInfo>();
      const reachableSuperMethods = new Map<string, MethodInfo>();
      const reachableSuperGetters = new Map<string, MethodInfo>();
      const superMethodsPool = new Map<string, MethodInfo>();
      const superGettersPool = new Map<string, MethodInfo>();
      const usedFieldNames = new Set<string>();
      const seenRefs = new Set<string>();
      const refQueue: MemberRef[] = [startRef];

      const findSuperKeyword = (root: ts.Node): ts.Node | undefined => {
        let hit: ts.Node | undefined;
        const scan = (node: ts.Node): void => {
          if (hit) return;
          if (node.kind === ts.SyntaxKind.SuperKeyword) {
            hit = node;
            return;
          }
          ts.forEachChild(node, scan);
        };
        scan(root);
        return hit;
      };

      while (refQueue.length > 0) {
        const ref = refQueue.pop()!;
        const key = `${ref.kind}:${ref.name}`;
        if (seenRefs.has(key)) continue;
        seenRefs.add(key);

        const m =
          ref.kind === "method"
            ? methods.get(ref.name)!
            : ref.kind === "getter"
              ? getters.get(ref.name)!
              : ref.kind === "super-method"
                ? superMethodsPool.get(ref.name)!
                : ref.kind === "super-getter"
                  ? superGettersPool.get(ref.name)!
                  : staticMethods.get(ref.name)!;
        if (ref.kind === "method") reachableMethods.set(ref.name, m);
        else if (ref.kind === "getter") reachableGetters.set(ref.name, m);
        else if (ref.kind === "super-method") reachableSuperMethods.set(ref.name, m);
        else if (ref.kind === "super-getter") reachableSuperGetters.set(ref.name, m);
        else reachableStatics.set(ref.name, m);

        if (hasClassTypeParams) {
          for (const tpName of m.typeParamNames) {
            if (classTypeParamNames.has(tpName)) {
              fail(
                m.sf === sf ? m.node : stmt,
                `method '${m.name}' declares type parameter '${tpName}' shadowing class type parameter of '${clsName}'`,
              );
            }
          }
        }
        if (m.definingDepth > 0 && m.baseTypeParamNames?.size) {
          const badBaseTp = referencesTypeParam(m.node, m.baseTypeParamNames, m.typeParamNames);
          if (badBaseTp) {
            fail(stmt, `inherited member '${m.name}' on subclass '${clsName}' references generic base-class type parameter`);
          }
        }
        if (m.sf !== sf || m.baseTypeSubst?.size) {
          const ownerLabel = `member '${m.name}'`;
          const fromSub = m.definingDepth === 0;
          // Rewrite method type parameters (constraints / defaults).
          const tpNodes =
            ts.isMethodDeclaration(m.node)
              ? m.node.typeParameters
              : ts.isPropertyDeclaration(m.node) && m.node.initializer && ts.isArrowFunction(m.node.initializer)
                ? m.node.initializer.typeParameters
                : undefined;
          if (tpNodes && tpNodes.length > 0) {
            m.typeParamsText = `<${tpNodes
              .map((tp) =>
                rewriteTypeNodeWithBase(
                  tp,
                  m.sf,
                  m.typeParamNames,
                  m.baseTypeSubst,
                  stmt,
                  ownerLabel,
                  classTypeParamNames,
                  fromSub,
                ),
              )
              .join(", ")}>`;
          }
          // Rewrite parameter types and default value initializers.
          if (m.paramNodes.length > 0) {
            const paramBound = new Set<string>();
            const rewrittenParams: string[] = [];
            for (const p of m.paramNodes) {
              const pStart = p.getStart(m.sf);
              const pRaw = m.sf.text.slice(pStart, p.getEnd());
              const pReps: Array<{ from: number; to: number; text: string }> = [];
              if (p.type) {
                const newType = rewriteTypeNodeWithBase(
                  p.type,
                  m.sf,
                  m.typeParamNames,
                  m.baseTypeSubst,
                  stmt,
                  ownerLabel,
                  classTypeParamNames,
                  fromSub,
                );
                if (newType !== p.type.getText(m.sf)) {
                  pReps.push({ from: p.type.getStart(m.sf) - pStart, to: p.type.getEnd() - pStart, text: newType });
                }
              }
              if (p.initializer && m.sf !== sf) {
                const initMap = new Map<ts.Node, string>();
                collectCrossFileExprRewrites(
                  p.initializer,
                  m.sf,
                  paramBound,
                  m.typeParamNames,
                  m.baseTypeSubst,
                  stmt,
                  ownerLabel,
                  initMap,
                  classTypeParamNames,
                  fromSub,
                );
                for (const [node, text] of initMap) {
                  pReps.push({ from: node.getStart(m.sf) - pStart, to: node.getEnd() - pStart, text });
                }
              }
              rewrittenParams.push(applySpanReplacements(pRaw, pReps));
              collectBoundNames(p.name, paramBound);
            }
            m.paramsText = rewrittenParams.join(", ");
          }
          // Rewrite return type annotation.
          const retTypeNode =
            ts.isMethodDeclaration(m.node) || ts.isGetAccessorDeclaration(m.node)
              ? m.node.type
              : ts.isPropertyDeclaration(m.node) && m.node.initializer && ts.isArrowFunction(m.node.initializer)
                ? m.node.initializer.type
                : undefined;
          if (retTypeNode) {
            m.returnTypeText = rewriteTypeNodeWithBase(
              retTypeNode,
              m.sf,
              m.typeParamNames,
              m.baseTypeSubst,
              stmt,
              ownerLabel,
              classTypeParamNames,
              fromSub,
            );
          }
          // Rewrite free value identifiers and type references in the method/getter body.
          const paramBound = new Set<string>();
          for (const p of m.paramNodes) collectBoundNames(p.name, paramBound);
          const bodyRewrites = new Map<ts.Node, string>();
          collectCrossFileExprRewrites(
            m.body,
            m.sf,
            paramBound,
            m.typeParamNames,
            m.baseTypeSubst,
            stmt,
            ownerLabel,
            bodyRewrites,
            classTypeParamNames,
            fromSub,
          );
          if (bodyRewrites.size > 0) m.extraNodeRewrites = bodyRewrites;
        }

        const isMutatedTarget = (node: ts.Node): boolean => {
          const p = node.parent;
          if (!p) return false;
          if (ts.isBinaryExpression(p) && p.left === node) {
            const op = p.operatorToken.kind;
            return (
              op === ts.SyntaxKind.EqualsToken ||
              op === ts.SyntaxKind.PlusEqualsToken ||
              op === ts.SyntaxKind.MinusEqualsToken ||
              op === ts.SyntaxKind.AsteriskEqualsToken ||
              op === ts.SyntaxKind.SlashEqualsToken ||
              op === ts.SyntaxKind.PercentEqualsToken ||
              op === ts.SyntaxKind.QuestionQuestionEqualsToken ||
              op === ts.SyntaxKind.BarBarEqualsToken ||
              op === ts.SyntaxKind.AmpersandAmpersandEqualsToken
            );
          }
          if ((ts.isPrefixUnaryExpression(p) || ts.isPostfixUnaryExpression(p)) &&
              (p.operator === ts.SyntaxKind.PlusPlusToken || p.operator === ts.SyntaxKind.MinusMinusToken)) {
            return true;
          }
          return false;
        };

        const inspect = (n: ts.Node): void => {
          const errNode = m.sf === sf ? n : stmt;
          if (isNestedThisBoundary(n, m.node)) {
            const badSuper = findSuperKeyword(n);
            if (badSuper) {
              fail(m.sf === sf ? badSuper : stmt, "class 'extends' inheritance with 'super' inside a nested function/class is not supported in the reproof subset");
            }
            if (isMemberThisBoundary(n)) {
              if (ts.isComputedPropertyName(n.name)) inspect(n.name.expression);
              return;
            }
            if (isClassThisBoundary(n)) {
              if (n.heritageClauses) {
                for (const hc of n.heritageClauses) inspect(hc);
              }
              for (const member of n.members) {
                if (member.name && ts.isComputedPropertyName(member.name)) inspect(member.name.expression);
              }
              return;
            }
            return;
          }
          if (ts.isPropertyAccessExpression(n) && n.expression.kind === ts.SyntaxKind.SuperKeyword) {
            if (n.questionDotToken) {
              fail(errNode, `method '${m.name}' on class '${clsName}' uses optional chaining on 'super'`);
            }
            if (ts.isPrivateIdentifier(n.name)) {
              fail(errNode, `method '${m.name}' on class '${clsName}' accesses private member on 'super'`);
            }
            const prop = memberNameText(n.name);
            if (!prop) {
              fail(errNode, `method '${m.name}' on class '${clsName}' accesses computed member on 'super'`);
            }
            if (ref.kind === "static") {
              fail(errNode, `static method '${m.name}' on class '${clsName}' uses unsupported 'super.${prop}'`);
            }
            if (n.parent && ts.isDeleteExpression(n.parent)) {
              fail(errNode, `method '${m.name}' on class '${clsName}' deletes 'super.${prop}'`);
            }
            if (isMutatedTarget(n)) {
              fail(errNode, `method '${m.name}' on class '${clsName}' assigns to 'super.${prop}'`);
            }
            const hit = resolveSuperMember(prop, m.definingDepth);
            if (hit.kind !== "method" && hit.kind !== "getter") {
              if (hit.kind === "instance-field") {
                fail(errNode, `method '${m.name}' on class '${clsName}' accesses instance field 'super.${prop}' (not on prototype)`);
              } else if (hit.kind === "setter-only") {
                fail(errNode, `method '${m.name}' on class '${clsName}' accesses setter-only 'super.${prop}'`);
              } else if (hit.kind === "abstract") {
                fail(errNode, `method '${m.name}' on class '${clsName}' calls abstract 'super.${prop}' with no body`);
              } else {
                fail(errNode, `method '${m.name}' on class '${clsName}' cannot resolve 'super.${prop}' on superclass chain`);
              }
              return;
            }
            const superKey = `super${hit.depth}__${prop}`;
            if (hit.kind === "method") {
              if (!(n.parent && ts.isCallExpression(n.parent) && n.parent.expression === n)) {
                fail(errNode, `method '${m.name}' on class '${clsName}' references unbound method 'super.${prop}'`);
              }
              if (!superMethodsPool.has(superKey)) superMethodsPool.set(superKey, hit.info);
              if (!m.superTargets) m.superTargets = new Map();
              m.superTargets.set(n, { kind: "method", key: superKey });
              refQueue.push({ kind: "super-method", name: superKey });
              return;
            }
            if (!superGettersPool.has(superKey)) superGettersPool.set(superKey, hit.info);
            if (!m.superTargets) m.superTargets = new Map();
            m.superTargets.set(n, { kind: "getter", key: superKey });
            refQueue.push({ kind: "super-getter", name: superKey });
            return;
          }
          if (n.kind === ts.SyntaxKind.SuperKeyword) {
            fail(errNode, "class 'extends' inheritance with unsupported 'super' form is not supported in the reproof subset");
          }
          if (ts.isPropertyAccessExpression(n) && n.expression.kind === ts.SyntaxKind.ThisKeyword) {
            if (n.questionDotToken) {
              fail(errNode, `method '${m.name}' on class '${clsName}' uses optional chaining on 'this'`);
            }
            const prop = memberNameText(n.name);
            if (!prop) {
              fail(errNode, `method '${m.name}' on class '${clsName}' accesses computed member on 'this'`);
            }
            if (ref.kind === "static") {
              if (staticMethods.has(prop)) {
                refQueue.push({ kind: "static", name: prop });
                return;
              }
              fail(errNode, `static method '${m.name}' on class '${clsName}' accesses inherited or undeclared member 'this.${prop}'`);
            }
            // Soundness guard: reject dynamic dispatch where an inherited base method/getter
            // accesses a method/getter/setter that is overridden or redeclared by a nearer subclass.
            // Plain data-field redeclaration (`ownFieldMap` with no method/getter/setter anywhere
            // in the chain) still refers to the single own property slot `__self.<prop>`.
            if (m.definingDepth > 0) {
              const targetDepth = memberMinDepth.get(prop);
              const isPlainDataFieldOnly = ownFieldMap.has(prop) && !callableOrAccessorNames.has(prop);
              if (targetDepth !== undefined && targetDepth < m.definingDepth && !isPlainDataFieldOnly) {
                fail(
                  errNode,
                  `inherited method '${m.name}' on subclass '${clsName}' dispatches dynamically to overridden member 'this.${prop}'`,
                );
              }
            }
            if (setterNames.has(prop) && isMutatedTarget(n)) {
              fail(errNode, `method '${m.name}' on class '${clsName}' assigns to setter 'this.${prop}'`);
            }
            if (ownFieldMap.has(prop)) {
              usedFieldNames.add(prop);
              return;
            }
            if (methods.has(prop)) {
              if (isMutatedTarget(n)) {
                fail(errNode, `method '${m.name}' on class '${clsName}' mutates method 'this.${prop}'`);
              }
              if (!(n.parent && ts.isCallExpression(n.parent) && n.parent.expression === n)) {
                fail(errNode, `method '${m.name}' on class '${clsName}' references unbound method 'this.${prop}'`);
              }
              refQueue.push({ kind: "method", name: prop });
              return;
            }
            if (getters.has(prop)) {
              if (isMutatedTarget(n)) {
                fail(errNode, `method '${m.name}' on class '${clsName}' assigns to setter/getter 'this.${prop}'`);
              }
              refQueue.push({ kind: "getter", name: prop });
              return;
            }
            fail(errNode, `method '${m.name}' on class '${clsName}' accesses inherited or undeclared member 'this.${prop}'`);
          }
          if (n.kind === ts.SyntaxKind.ThisKeyword) {
            fail(errNode, `method '${m.name}' on class '${clsName}' uses escaping or dynamically-indexed 'this'`);
          }
          if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === clsName) {
            const prop = memberNameText(n.name);
            if (prop && staticMethods.has(prop)) {
              refQueue.push({ kind: "static", name: prop });
            }
          }
          ts.forEachChild(n, inspect);
        };
        inspect(m.node);
      }

      const usedFields = allProps.filter((f) => usedFieldNames.has(f.name));
      for (const f of usedFields) {
        if (f.definingDepth > 0 && f.baseTypeParamNames?.size && f.typeNode) {
          const badBaseTp = referencesTypeParam(f.typeNode, f.baseTypeParamNames, new Set());
          if (badBaseTp) {
            fail(stmt, `inherited field '${f.name}' on subclass '${clsName}' references generic base-class type parameter`);
          }
        }
        if (f.sf !== sf || f.baseTypeSubst?.size) {
          const ownerLabel = `field '${f.name}'`;
          const fromSub = f.definingDepth === 0;
          if (f.typeNode) {
            f.typeText = rewriteTypeNodeWithBase(
              f.typeNode,
              f.sf,
              new Set(),
              f.baseTypeSubst,
              stmt,
              ownerLabel,
              classTypeParamNames,
              fromSub,
            );
          } else if (f.sf !== sf) {
            const isArr = f.typeText.endsWith("[]");
            const baseIdent = isArr ? f.typeText.slice(0, -2) : f.typeText;
            const PRIMITIVES = new Set(["string", "number", "bigint", "boolean", "unknown", "any", "void", "never"]);
            if (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(baseIdent) && !PRIMITIVES.has(baseIdent) && !BUILTIN_TYPE_NAMES.has(baseIdent)) {
              const subst = f.baseTypeSubst?.get(baseIdent);
              const rewritten = subst
                ? rewriteTypeNodeWithBase(
                    subst.node,
                    subst.sf,
                    subst.fromSubclass ? classTypeParamNames : new Set(),
                    subst.subst,
                    stmt,
                    ownerLabel,
                    classTypeParamNames,
                    subst.fromSubclass,
                    1,
                  )
                : resolveBaseSymbol(f.sf, baseIdent, "type", stmt, ownerLabel);
              f.typeText = isArr ? `${rewritten}[]` : rewritten;
            }
          }
        }
      }

      // Reject mutating super getters (getters return R, not [State, R]).
      for (const g of reachableSuperGetters.values()) {
        if (collectThisMutations(g.body, usedFieldNames, g.superTargets).mutatesField) {
          fail(stmt, `inherited getter 'super.${g.name}' on subclass '${clsName}' mutates instance state`);
        }
      }

      const callGraph = new Map<string, Set<string>>();
      const allCallableMap = new Map<string, MethodInfo>();
      for (const [mKey, m] of reachableMethods) {
        allCallableMap.set(mKey, m);
        const { mutatesField, calledThisMethods } = collectThisMutations(m.body, usedFieldNames, m.superTargets);
        m.mutates = mutatesField;
        callGraph.set(mKey, calledThisMethods);
      }
      for (const [sKey, m] of reachableSuperMethods) {
        allCallableMap.set(sKey, m);
        const { mutatesField, calledThisMethods } = collectThisMutations(m.body, usedFieldNames, m.superTargets);
        m.mutates = mutatesField;
        callGraph.set(sKey, calledThisMethods);
      }
      let changed = true;
      while (changed) {
        changed = false;
        for (const [cKey, m] of allCallableMap) {
          if (m.mutates) continue;
          for (const callee of callGraph.get(cKey) ?? []) {
            if (allCallableMap.get(callee)?.mutates) {
              m.mutates = true;
              changed = true;
            }
          }
        }
      }

      // Compute lifted subclass type parameters actually referenced by state fields / reachable members.
      const collectTypeParamRefsInNode = (
        root: ts.Node,
        candidates: ReadonlySet<string>,
        shadowed: ReadonlySet<string>,
        out: Set<string>,
      ): void => {
        if (candidates.size === 0) return;
        const walk = (n: ts.Node, bound: ReadonlySet<string>): void => {
          if (ts.isFunctionTypeNode(n) || ts.isConstructorTypeNode(n) || ts.isMethodSignature(n)) {
            const nextBound = n.typeParameters?.length
              ? new Set([...bound, ...n.typeParameters.map((tp) => tp.name.text)])
              : bound;
            ts.forEachChild(n, (c) => walk(c, nextBound));
            return;
          }
          if (ts.isMappedTypeNode(n)) {
            const nextBound = new Set([...bound, n.typeParameter.name.text]);
            ts.forEachChild(n, (c) => walk(c, nextBound));
            return;
          }
          if (ts.isConditionalTypeNode(n)) {
            const inferred = new Set<string>(bound);
            const scanInfer = (x: ts.Node): void => {
              if (ts.isInferTypeNode(x)) inferred.add(x.typeParameter.name.text);
              ts.forEachChild(x, scanInfer);
            };
            scanInfer(n.extendsType);
            walk(n.checkType, bound);
            walk(n.extendsType, bound);
            walk(n.trueType, inferred);
            walk(n.falseType, bound);
            return;
          }
          if (ts.isTypeReferenceNode(n)) {
            let base: ts.EntityName = n.typeName;
            while (ts.isQualifiedName(base)) base = base.left;
            if (candidates.has(base.text) && !bound.has(base.text)) out.add(base.text);
            if (n.typeArguments) {
              for (const arg of n.typeArguments) walk(arg, bound);
            }
            return;
          }
          ts.forEachChild(n, (c) => walk(c, bound));
        };
        walk(root, shadowed);
      };

      const collectTypeParamRefsInTypeText = (
        typeText: string,
        candidates: ReadonlySet<string>,
        shadowed: ReadonlySet<string>,
        out: Set<string>,
      ): void => {
        if (candidates.size === 0 || !typeText.trim()) return;
        const tmpSf = ts.createSourceFile("__t.ts", `type __T = ${typeText};`, ts.ScriptTarget.Latest, true);
        collectTypeParamRefsInNode(tmpSf, candidates, shadowed, out);
      };

      const closeClassTypeParams = (used: Set<string>): ts.TypeParameterDeclaration[] => {
        if (!stmt.typeParameters?.length || used.size === 0) return [];
        let grew = true;
        while (grew) {
          grew = false;
          for (const tp of stmt.typeParameters) {
            if (!used.has(tp.name.text)) continue;
            const deps = new Set<string>();
            if (tp.constraint) collectTypeParamRefsInNode(tp.constraint, classTypeParamNames, new Set(), deps);
            if (tp.default) collectTypeParamRefsInNode(tp.default, classTypeParamNames, new Set(), deps);
            for (const d of deps) {
              if (!used.has(d)) {
                used.add(d);
                grew = true;
              }
            }
          }
        }
        return stmt.typeParameters.filter((tp) => used.has(tp.name.text));
      };

      let stateClassTypeParams: ts.TypeParameterDeclaration[] | undefined;
      let liftedClassTypeParams: ts.TypeParameterDeclaration[] | undefined;
      if (hasClassTypeParams) {
        const stateUsed = new Set<string>();
        for (const f of usedFields) {
          collectTypeParamRefsInTypeText(f.typeText, classTypeParamNames, new Set(), stateUsed);
        }
        const allUsed = new Set<string>(stateUsed);
        const allReachableMembers = [
          ...reachableMethods.values(),
          ...reachableGetters.values(),
          ...reachableSuperMethods.values(),
          ...reachableSuperGetters.values(),
        ];
        for (const m of allReachableMembers) {
          if (m.definingDepth === 0) {
            collectTypeParamRefsInNode(m.node, classTypeParamNames, m.typeParamNames, allUsed);
          }
          if (m.typeParamsText) {
            const tmpSf = ts.createSourceFile("__tp.ts", `function __f${m.typeParamsText}() {}`, ts.ScriptTarget.Latest, true);
            collectTypeParamRefsInNode(tmpSf, classTypeParamNames, m.typeParamNames, allUsed);
          }
          if (m.paramsText) {
            const tmpSf = ts.createSourceFile("__p.ts", `function __f(${m.paramsText}) {}`, ts.ScriptTarget.Latest, true);
            collectTypeParamRefsInNode(tmpSf, classTypeParamNames, m.typeParamNames, allUsed);
          }
          if (m.returnTypeText) {
            collectTypeParamRefsInTypeText(m.returnTypeText, classTypeParamNames, m.typeParamNames, allUsed);
          }
          if (m.extraNodeRewrites) {
            for (const [origNode, text] of m.extraNodeRewrites) {
              if (ts.isTypeNode(origNode) || (origNode.parent && ts.isTypeReferenceNode(origNode.parent))) {
                collectTypeParamRefsInTypeText(text, classTypeParamNames, m.typeParamNames, allUsed);
              }
            }
          }
        }
        const closedState = closeClassTypeParams(stateUsed);
        const closedAll = closeClassTypeParams(allUsed);
        if (closedState.length > 0) stateClassTypeParams = closedState;
        if (closedAll.length > 0) liftedClassTypeParams = closedAll;
      }

      const emitAsStateful = usedFields.length > 0;

      classes.set(clsName, {
        name: clsName,
        node: stmt,
        fields: usedFields,
        inlineConstFields: [],
        ctorParams: [],
        ctorPrelude: [],
        ctorBody: undefined,
        methods: reachableMethods,
        staticMethods: reachableStatics,
        getters: reachableGetters,
        superMethods: reachableSuperMethods.size > 0 ? reachableSuperMethods : undefined,
        superGetters: reachableSuperGetters.size > 0 ? reachableSuperGetters : undefined,
        callGraph,
        isStateful: emitAsStateful,
        isolatedStateName: emitAsStateful ? `${clsName}__${projectionTarget}__State` : "",
        stateClassTypeParams,
        liftedClassTypeParams,
      });
      continue;
    }

    const fieldNames = new Set(allProps.map((f) => f.name));
    const callGraph = new Map<string, Set<string>>();
    for (const m of methods.values()) {
      const { mutatesField, calledThisMethods } = collectThisMutations(m.body, fieldNames);
      m.mutates = mutatesField;
      callGraph.set(m.name, calledThisMethods);
    }
    // Propagate mutates through internal this.method() calls
    let changed = true;
    while (changed) {
      changed = false;
      for (const m of methods.values()) {
        if (m.mutates) continue;
        for (const callee of callGraph.get(m.name) ?? []) {
          if (methods.get(callee)?.mutates) {
            m.mutates = true;
            changed = true;
          }
        }
      }
    }
    const isStateful = [...methods.values()].some((m) => m.mutates);
    const inlineConstFields = isStateful
      ? []
      : allProps.filter((f) => !f.fromCtorParam && f.initText !== undefined);
    const fields = isStateful
      ? allProps
      : allProps.filter((f) => f.fromCtorParam || f.initText === undefined);

    classes.set(clsName, {
      name: clsName,
      node: stmt,
      fields,
      inlineConstFields,
      ctorParams,
      ctorPrelude,
      ctorBody,
      methods,
      staticMethods,
      getters,
      callGraph,
      isStateful,
    });
  }

  const outParts: string[] = [];
  if (synthesizedBaseDecls.length > 0) {
    const synthLines: string[] = [];
    for (const d of synthesizedBaseDecls) {
      if (d.kind === "const") {
        synthLines.push(`const ${d.alias} = ${d.initText};`);
      } else {
        const typeKw = d.isTypeOnly ? "type " : "";
        const specStr = JSON.stringify(d.spec);
        if (d.importKind === "default") {
          synthLines.push(`import ${typeKw}${d.alias} from ${specStr};`);
        } else if (d.importKind === "namespace") {
          synthLines.push(`import ${typeKw}* as ${d.alias} from ${specStr};`);
        } else {
          synthLines.push(`import ${typeKw}{ ${d.exportedName} as ${d.alias} } from ${specStr};`);
        }
      }
    }
    outParts.push(synthLines.join("\n"));
  }
  for (const stmt of sf.statements) {
    if (ts.isClassDeclaration(stmt)) {
      if (stmt.name && preservedErrorClasses.has(stmt.name.text)) {
        outParts.push(stmt.getText(sf));
        continue;
      }
      if (!stmt.name || !classes.has(stmt.name.text)) continue;
      const cls = classes.get(stmt.name.text)!;
      const lines: string[] = [];

      // Emit state interface + constructor function when stateful or when `new C()` is used
      const fieldTypeText = (f: FieldInfo): string =>
        f.isOptional && !/\bundefined\b/.test(f.typeText) ? `${f.typeText} | undefined` : f.typeText;
      const formatClassTp = (tp: ts.TypeParameterDeclaration, keepDefault: boolean): string => {
        let text = tp.name.text;
        if (tp.constraint) text += ` extends ${tp.constraint.getText(sf)}`;
        if (keepDefault && tp.default) text += ` = ${tp.default.getText(sf)}`;
        return text;
      };
      const combineTypeParams = (methodTpText: string, methodNode?: ts.Node): string => {
        const lifted = cls.liftedClassTypeParams;
        if (!lifted || lifted.length === 0) return methodTpText;
        if (!methodTpText) {
          return `<${lifted.map((tp) => formatClassTp(tp, true)).join(", ")}>`;
        }
        const mTpNodes =
          methodNode && ts.isMethodDeclaration(methodNode)
            ? methodNode.typeParameters
            : methodNode && ts.isPropertyDeclaration(methodNode) && methodNode.initializer && ts.isArrowFunction(methodNode.initializer)
              ? methodNode.initializer.typeParameters
              : undefined;
        const methodHasRequired = mTpNodes ? mTpNodes.some((tp) => !tp.default) : true;
        const classPart = lifted.map((tp) => formatClassTp(tp, !methodHasRequired)).join(", ");
        return `<${classPart}, ${methodTpText.slice(1, -1)}>`;
      };
      const stateTypeName = cls.isolatedStateName !== undefined ? cls.isolatedStateName : `${cls.name}__State`;
      const stateTypeDeclParams = cls.stateClassTypeParams?.length
        ? `<${cls.stateClassTypeParams.map((tp) => formatClassTp(tp, true)).join(", ")}>`
        : "";
      const stateTypeRef = cls.stateClassTypeParams?.length
        ? `${stateTypeName}<${cls.stateClassTypeParams.map((tp) => tp.name.text).join(", ")}>`
        : stateTypeName;
      if (cls.isolatedStateName !== undefined) {
        if (cls.isStateful && cls.fields.length > 0) {
          lines.push(`interface ${stateTypeName}${stateTypeDeclParams} { ${cls.fields.map((f) => `${f.name}${f.isOptional ? "?" : ""}: ${f.typeText};`).join(" ")} }`);
        }
      } else if (cls.fields.length > 0) {
        lines.push(`interface ${stateTypeName} { ${cls.fields.map((f) => `${f.name}${f.isOptional ? "?" : ""}: ${f.typeText};`).join(" ")} }`);
        const ctorSig = cls.ctorParams.map((p) => `${p.name}: ${p.typeText}`).join(", ");
        const initProps = cls.fields.map((f) => {
          if (f.fromCtorParam) return f.name;
          if (f.initText) return `${f.name}: ${f.initText}`;
          return f.name;
        });
        if ((cls.ctorBody && cls.ctorBody.statements.length > 0) || cls.ctorPrelude.length > 0) {
          const ctorFieldNames = new Set(cls.fields.map((f) => f.name));
          const decls = cls.fields
            .map((f) =>
              f.fromCtorParam
                ? `  let ${fieldVar(f.name)}: ${f.typeText} = ${f.name};`
                : `  let ${fieldVar(f.name)}: ${f.typeText} = ${f.initText ?? "0"};`,
            )
            .join("\n");
          const bodyText = (cls.ctorBody?.statements ?? [])
            .map((s) => `  ${rewriteCtorStmt(s, sf, ctorFieldNames)}`)
            .join("\n");
          const preludeText = cls.ctorPrelude.join("\n");
          const packFields = cls.fields.map((f) => `${f.name}: ${fieldVar(f.name)}`).join(", ");
          lines.push(`function ${cls.name}__new(${ctorSig}): ${stateTypeName} {\n${preludeText}\n${decls}\n${bodyText}\n  return { ${packFields} };\n}`);
        } else {
          lines.push(`function ${cls.name}__new(${ctorSig}): ${stateTypeName} {\n  return { ${initProps.join(", ")} };\n}`);
        }
      } else {
        lines.push(`type ${stateTypeName} = number;`);
        lines.push(`function ${cls.name}__new(): ${stateTypeName} { return 0; }`);
      }

      const emitGetter = (fnName: string, g: MethodInfo): void => {
        const retAnn = g.returnTypeText ? `: ${g.returnTypeText}` : "";
        const tpText = combineTypeParams("", g.node);
        const body = rewriteMethodBody(g.body, g.sf, cls, g);
        if (cls.isStateful) {
          const unpack = cls.fields.map((f) => `  const ${fieldVar(f.name)}: ${f.typeText} = __self.${f.name};`).join("\n");
          lines.push(`function ${fnName}${tpText}(__self: ${stateTypeRef})${retAnn} {\n${unpack}\n${body}\n}`);
        } else {
          const fParams = cls.fields.map((f) => `${fieldVar(f.name)}: ${f.typeText}`).join(", ");
          lines.push(`function ${fnName}${tpText}(${fParams})${retAnn} {\n${body}\n}`);
        }
      };

      const emitMethod = (fnName: string, m: MethodInfo): void => {
        const asyncKw = m.isAsync ? "async " : "";
        const tpText = combineTypeParams(m.typeParamsText, m.node);
        const body = rewriteMethodBody(m.body, m.sf, cls, m);
        if (cls.isStateful) {
          const sigParams = m.paramsText ? `__self: ${stateTypeRef}, ${m.paramsText}` : `__self: ${stateTypeRef}`;
          const kw = m.mutates ? "let" : "const";
          const unpack = cls.fields.map((f) => `  ${kw} ${fieldVar(f.name)}: ${fieldTypeText(f)} = __self.${f.name};`).join("\n");
          const retType = m.mutates
            ? (m.isVoid ? stateTypeRef : (m.returnTypeText ? `[${stateTypeRef}, ${m.returnTypeText}]` : ""))
            : m.returnTypeText;
          const retAnn = retType ? `: ${retType}` : "";
          lines.push(`${asyncKw}function ${fnName}${tpText}(${sigParams})${retAnn} {\n${unpack}\n${body}\n}`);
        } else {
          const fParams = cls.fields.map((f) => `${fieldVar(f.name)}: ${f.typeText}`).join(", ");
          const sigParams = fParams ? (m.paramsText ? `${fParams}, ${m.paramsText}` : fParams) : m.paramsText;
          const retAnn = m.returnTypeText ? `: ${m.returnTypeText}` : "";
          lines.push(`${asyncKw}function ${fnName}${tpText}(${sigParams})${retAnn} {\n${body}\n}`);
        }
      };

      // Emit getters & super getters
      for (const g of cls.getters.values()) emitGetter(`${cls.name}__${g.name}`, g);
      if (cls.superGetters) {
        for (const [sKey, g] of cls.superGetters) emitGetter(`${cls.name}__${sKey}`, g);
      }

      // Emit static methods
      for (const m of cls.staticMethods.values()) {
        const asyncKw = m.isAsync ? "async " : "";
        const body = rewriteMethodBody(m.body, m.sf, cls, m);
        const retAnn = m.returnTypeText && m.returnTypeText !== "void" ? `: ${m.returnTypeText}` : "";
        lines.push(`${asyncKw}function ${cls.name}__${m.name}${m.typeParamsText}(${m.paramsText})${retAnn} {\n${body}\n}`);
      }

      // Emit super methods & methods
      if (cls.superMethods) {
        for (const [sKey, m] of cls.superMethods) emitMethod(`${cls.name}__${sKey}`, m);
      }
      for (const m of cls.methods.values()) emitMethod(`${cls.name}__${m.name}`, m);

      // If entryName directly targets a method or getter of this class (and no top-level fn has that name), expose it!
      if (!topLevelFnNames.has(entryName)) {
        const target = cls.methods.get(entryName) ?? cls.getters.get(entryName);
        if (target && !cls.isStateful) {
          const tpText = combineTypeParams(target.typeParamsText, target.node);
          const body = rewriteMethodBody(target.body, target.sf, cls, target);
          // Only include constructor fields actually referenced by the desugared body (dead-field elimination).
          const usedFields = cls.fields.filter((f) => new RegExp(`\\b${fieldVar(f.name)}\\b`).test(body));
          const fParams = usedFields.map((f) => `${fieldVar(f.name)}: ${f.typeText}`).join(", ");
          const sigParams = fParams ? (target.paramsText ? `${fParams}, ${target.paramsText}` : fParams) : target.paramsText;
          const retAnn = target.returnTypeText && target.returnTypeText !== "void" ? `: ${target.returnTypeText}` : "";
          lines.push(`export function ${entryName}${tpText}(${sigParams})${retAnn} {\n${body}\n}`);
        } else if (target && cls.isolatedStateName) {
          const tpText = combineTypeParams(target.typeParamsText, target.node);
          const sigParams = target.paramsText ? `__self: ${stateTypeRef}, ${target.paramsText}` : `__self: ${stateTypeRef}`;
          const retType = target.mutates
            ? (target.isVoid ? stateTypeRef : (target.returnTypeText ? `[${stateTypeRef}, ${target.returnTypeText}]` : ""))
            : target.returnTypeText;
          const callArgs = target.paramNodes.map((p) => {
            if (!ts.isIdentifier(p.name)) {
              fail(p, `destructured parameters on bare-entry isolated method '${target.name}' are not supported; pass '--entry ${cls.name}__${target.name}'`);
            }
            return p.name.text;
          }).join(", ");
          const fullArgs = callArgs ? `__self, ${callArgs}` : "__self";
          const retAnn = retType ? `: ${retType}` : "";
          const callTpArgs = cls.liftedClassTypeParams?.length && target.typeParamNames.size === 0
            ? `<${cls.liftedClassTypeParams.map((tp) => tp.name.text).join(", ")}>`
            : "";
          lines.push(`export function ${entryName}${tpText}(${sigParams})${retAnn} {\n  return ${cls.name}__${target.name}${callTpArgs}(${fullArgs});\n}`);
        }
      }

      outParts.push(lines.join("\n\n"));
    } else {
      outParts.push(rewriteTopLevelFunction(stmt, sf, classes));
    }
  }

  return { source: outParts.join("\n\n"), skippedClasses };
}
