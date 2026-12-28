// Desugars pure TypeScript classes (stateless, readonly-field, getter-bearing,
// and mutable stateful classes) into plain module-scope TypeScript functions and
// state records so reproof can prove class-elimination refactors (e.g. class ->
// module-scope functions / state transitions) directly in Lean.
import ts from "typescript";

interface FieldInfo {
  name: string;
  typeText: string;
  initText?: string;
  fromCtorParam: boolean;
  isReadonly: boolean;
}

interface MethodInfo {
  name: string;
  isGetter: boolean;
  isStatic: boolean;
  isAsync: boolean;
  isVoid: boolean;
  mutates: boolean;
  paramsText: string;
  paramNodes: readonly ts.ParameterDeclaration[];
  returnTypeText: string;
  body: ts.Block | ts.Expression;
  node: ts.ClassElement;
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
  callGraph: Map<string, Set<string>>;
  isStateful: boolean;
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

function collectThisMutations(body: ts.Block | ts.Expression, fieldNames: Set<string>): { mutatesField: boolean; calledThisMethods: Set<string> } {
  let mutatesField = false;
  const calledThisMethods = new Set<string>();
  const walk = (n: ts.Node): void => {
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
  let tmpCounter = 0;

  const rewriteExpr = (node: ts.Node): string => {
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
    // this.method(args)
    if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      node.expression.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      const mName = memberNameText(node.expression.name);
      const target = mName ? cls.methods.get(mName) : undefined;
      if (target && mName) {
        const argList = node.arguments.map((a) => rewriteExpr(a)).join(", ");
        if (cls.isStateful) {
          const allArgs = argList ? `${statePackExpr}, ${argList}` : statePackExpr;
          return `${cls.name}__${mName}(${allArgs})`;
        }
        const allArgs = ctorFieldArgs ? (argList ? `${ctorFieldArgs}, ${argList}` : ctorFieldArgs) : argList;
        return `${cls.name}__${mName}(${allArgs})`;
      }
    }
    // this.field or this.getter
    if (ts.isPropertyAccessExpression(node) && node.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const prop = memberNameText(node.name) ?? node.name.text;
      if (inlineMap.has(prop)) return `(${inlineMap.get(prop)!})`;
      if (cls.getters.has(prop)) {
        if (cls.isStateful) return `${cls.name}__${prop}(${statePackExpr})`;
        return `${cls.name}__${prop}(${ctorFieldArgs})`;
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
        return `return [${statePackExpr}, ${rewriteExpr(stmt.expression)}];`;
      }
      if (!stmt.expression) return "return;";
      return `return ${rewriteExpr(stmt.expression)};`;
    }
    // Statement-level call to another mutating void method: `this.other(a);`
    if (
      cls.isStateful &&
      ts.isExpressionStatement(stmt) &&
      ts.isCallExpression(stmt.expression) &&
      ts.isPropertyAccessExpression(stmt.expression.expression) &&
      stmt.expression.expression.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      const mName = stmt.expression.expression.name.text;
      const target = cls.methods.get(mName);
      if (target && target.mutates && target.isVoid) {
        const argList = stmt.expression.arguments.map((a) => rewriteExpr(a)).join(", ");
        const allArgs = argList ? `${statePackExpr}, ${argList}` : statePackExpr;
        const tmp = `__st${++tmpCounter}`;
        const assigns = cls.fields.map((f) => `${fieldVar(f.name)} = ${tmp}.${f.name};`).join(" ");
        return `{ const ${tmp} = ${cls.name}__${mName}(${allArgs}); ${assigns} }`;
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
    const visit = (child: ts.Node): void => {
      if (ts.isCallExpression(child) && ts.isPropertyAccessExpression(child.expression)) {
        const recv = child.expression.expression;
        const mName = memberNameText(child.expression.name);
        if (
          mName &&
          ((recv.kind === ts.SyntaxKind.ThisKeyword && (cls.methods.has(mName) || (method.isStatic && cls.staticMethods.has(mName)))) ||
            (ts.isIdentifier(recv) && recv.text === cls.name && cls.staticMethods.has(mName)))
        ) {
          replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
          return;
        }
      }
      if (ts.isPropertyAccessExpression(child) && child.expression.kind === ts.SyntaxKind.ThisKeyword) {
        replacements.push({ from: child.getStart(sf) - start, to: child.getEnd() - start, text: rewriteExpr(child) });
        return;
      }
      ts.forEachChild(child, visit);
    };
    ts.forEachChild(node, visit);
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
): Set<string> {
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
            out.add(`${className}__${mName}`);
            return;
          }
          if (ts.isIdentifier(n.expression) && n.expression.text === className && !bound.has(className)) {
            out.add(className);
            out.add(`${className}__${mName}`);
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
      } else if (n.kind === ts.SyntaxKind.ThisKeyword) {
        // Escaping or dynamically-indexed `this` (e.g. `this[key]`, `fn(this)`, `return this`).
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

export function desugarClasses(
  sourceText: string,
  fileName: string,
  entryName: string,
  fail: (node: ts.Node, msg: string) => never,
): DesugarClassesResult {
  const skippedClasses = new Map<string, string>();
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const hasClass = sf.statements.some((s) => ts.isClassDeclaration(s));
  if (!hasClass) return { source: sourceText, skippedClasses };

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
      for (const ref of collectReferencedIds(node)) {
        if (declsByName.has(ref) && !reachableNames.has(ref)) queue.push(ref);
      }
    }
  }

  for (const stmt of sf.statements) {
    if (!ts.isClassDeclaration(stmt)) continue;
    if (!stmt.name) continue;
    const clsName = stmt.name.text;
    if (!reachableNames.has(clsName)) {
      skippedClasses.set(clsName, classSkipReason(stmt));
      continue;
    }
    if (stmt.typeParameters?.length) fail(stmt, "generic classes are not supported in the reproof subset");
    if (stmt.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)) {
      fail(stmt, "class 'extends' inheritance is not supported in the reproof subset");
    }
    const allProps: FieldInfo[] = [];
    const ctorParams: { name: string; typeText: string; isParamProp: boolean }[] = [];
    let ctorBody: ts.Block | undefined;
    const methods = new Map<string, MethodInfo>();
    const staticMethods = new Map<string, MethodInfo>();
    const getters = new Map<string, MethodInfo>();

    const ctorPrelude: string[] = [];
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
              fromCtorParam: true,
              isReadonly: hasModifier(p, ts.SyntaxKind.ReadonlyKeyword),
            });
          }
        }
        ctorBody = member.body;
      } else if (ts.isPropertyDeclaration(member)) {
        if (hasModifier(member, ts.SyntaxKind.StaticKeyword)) continue;
        const propName = memberNameText(member.name);
        if (!propName) fail(member, "computed class property names are not supported");
        if (member.initializer && ts.isArrowFunction(member.initializer)) {
          const arrow = member.initializer;
          const isVoid = arrow.type?.kind === ts.SyntaxKind.VoidKeyword;
          methods.set(propName, {
            name: propName,
            isGetter: false,
            isStatic: false,
            isAsync: hasModifier(arrow, ts.SyntaxKind.AsyncKeyword),
            isVoid,
            mutates: false,
            paramsText: arrow.parameters.map((p) => p.getText(sf)).join(", "),
            paramNodes: arrow.parameters,
            returnTypeText: arrow.type ? arrow.type.getText(sf) : "",
            body: arrow.body,
            node: member,
          });
          continue;
        }
        const initText = member.initializer?.getText(sf);
        const typeText = member.type?.getText(sf) ?? (member.initializer ? inferFieldTypeFromInit(member.initializer, sf) : "unknown") ?? "unknown";
        allProps.push({
          name: propName,
          typeText,
          initText,
          fromCtorParam: false,
          isReadonly: hasModifier(member, ts.SyntaxKind.ReadonlyKeyword),
        });
      } else if (ts.isMethodDeclaration(member)) {
        const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
        const mName = memberNameText(member.name);
        if (!mName) fail(member, "computed method names are not supported");
        if (!member.body) fail(member, `method '${mName}' has no body`);
        const isVoid = !member.type || member.type.kind === ts.SyntaxKind.VoidKeyword;
        const info: MethodInfo = {
          name: mName,
          isGetter: false,
          isStatic,
          isAsync: hasModifier(member, ts.SyntaxKind.AsyncKeyword),
          isVoid,
          mutates: false,
          paramsText: member.parameters.map((p) => p.getText(sf)).join(", "),
          paramNodes: member.parameters,
          returnTypeText: member.type ? member.type.getText(sf) : "void",
          body: member.body,
          node: member,
        };
        if (isStatic) staticMethods.set(mName, info);
        else methods.set(mName, info);
      } else if (ts.isGetAccessorDeclaration(member)) {
        if (hasModifier(member, ts.SyntaxKind.StaticKeyword)) continue;
        const gName = memberNameText(member.name);
        if (!gName) fail(member, "computed getter names are not supported");
        if (!member.body) fail(member, `getter '${gName}' has no body`);
        getters.set(gName, {
          name: gName,
          isGetter: true,
          isStatic: false,
          isAsync: false,
          isVoid: false,
          mutates: false,
          paramsText: "",
          paramNodes: [],
          returnTypeText: member.type ? member.type.getText(sf) : "",
          body: member.body,
          node: member,
        });
      }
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
  for (const stmt of sf.statements) {
    if (ts.isClassDeclaration(stmt)) {
      if (!stmt.name || !classes.has(stmt.name.text)) continue;
      const cls = classes.get(stmt.name.text)!;
      const lines: string[] = [];

      // Emit state interface + constructor function when stateful or when `new C()` is used
      if (cls.fields.length > 0) {
        lines.push(`interface ${cls.name}__State { ${cls.fields.map((f) => `${f.name}: ${f.typeText};`).join(" ")} }`);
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
          lines.push(`function ${cls.name}__new(${ctorSig}): ${cls.name}__State {\n${preludeText}\n${decls}\n${bodyText}\n  return { ${packFields} };\n}`);
        } else {
          lines.push(`function ${cls.name}__new(${ctorSig}): ${cls.name}__State {\n  return { ${initProps.join(", ")} };\n}`);
        }
      } else {
        lines.push(`type ${cls.name}__State = number;`);
        lines.push(`function ${cls.name}__new(): ${cls.name}__State { return 0; }`);
      }

      // Emit getters
      for (const g of cls.getters.values()) {
        const retAnn = g.returnTypeText ? `: ${g.returnTypeText}` : "";
        const body = rewriteMethodBody(g.body, sf, cls, g);
        if (cls.isStateful) {
          const unpack = cls.fields.map((f) => `  const ${fieldVar(f.name)}: ${f.typeText} = __self.${f.name};`).join("\n");
          lines.push(`function ${cls.name}__${g.name}(__self: ${cls.name}__State)${retAnn} {\n${unpack}\n${body}\n}`);
        } else {
          const fParams = cls.fields.map((f) => `${fieldVar(f.name)}: ${f.typeText}`).join(", ");
          lines.push(`function ${cls.name}__${g.name}(${fParams})${retAnn} {\n${body}\n}`);
        }
      }

      // Emit static methods
      for (const m of cls.staticMethods.values()) {
        const asyncKw = m.isAsync ? "async " : "";
        const body = rewriteMethodBody(m.body, sf, cls, m);
        const retAnn = m.returnTypeText && m.returnTypeText !== "void" ? `: ${m.returnTypeText}` : "";
        lines.push(`${asyncKw}function ${cls.name}__${m.name}(${m.paramsText})${retAnn} {\n${body}\n}`);
      }

      // Emit methods
      for (const m of cls.methods.values()) {
        const asyncKw = m.isAsync ? "async " : "";
        const body = rewriteMethodBody(m.body, sf, cls, m);
        if (cls.isStateful) {
          // For a directly-targeted non-mutating leaf method on a stateful class, project
          // `__self` down to only the fields this method reads so unrelated class-wide
          // field refactors do not trigger false signature refutations.
          const isDirectNonMutatingLeaf =
            entryName === `${cls.name}__${m.name}` &&
            !m.mutates &&
            (cls.callGraph.get(m.name)?.size ?? 0) === 0 &&
            !/\b__self\b/.test(body) &&
            ![...cls.getters.keys()].some((g) => new RegExp(`\\b${cls.name}__${g}\\b`).test(body));
          if (isDirectNonMutatingLeaf) {
            const usedFields = cls.fields.filter((f) => new RegExp(`\\b${fieldVar(f.name)}\\b`).test(body));
            if (usedFields.length < cls.fields.length) {
              const retAnn = m.returnTypeText ? `: ${m.returnTypeText}` : "";
              if (usedFields.length > 0) {
                const leafState = `${cls.name}__${m.name}__State`;
                lines.push(`interface ${leafState} { ${usedFields.map((f) => `${f.name}: ${f.typeText};`).join(" ")} }`);
                const sigParams = m.paramsText ? `__self: ${leafState}, ${m.paramsText}` : `__self: ${leafState}`;
                const unpack = usedFields.map((f) => `  const ${fieldVar(f.name)}: ${f.typeText} = __self.${f.name};`).join("\n");
                lines.push(`${asyncKw}function ${cls.name}__${m.name}(${sigParams})${retAnn} {\n${unpack}\n${body}\n}`);
              } else {
                lines.push(`${asyncKw}function ${cls.name}__${m.name}(${m.paramsText})${retAnn} {\n${body}\n}`);
              }
              continue;
            }
          }
          const sigParams = m.paramsText ? `__self: ${cls.name}__State, ${m.paramsText}` : `__self: ${cls.name}__State`;
          const kw = m.mutates ? "let" : "const";
          const unpack = cls.fields.map((f) => `  ${kw} ${fieldVar(f.name)}: ${f.typeText} = __self.${f.name};`).join("\n");
          const retType = m.mutates
            ? (m.isVoid ? `${cls.name}__State` : `[${cls.name}__State, ${m.returnTypeText}]`)
            : m.returnTypeText;
          lines.push(`${asyncKw}function ${cls.name}__${m.name}(${sigParams}): ${retType} {\n${unpack}\n${body}\n}`);
        } else {
          const fParams = cls.fields.map((f) => `${fieldVar(f.name)}: ${f.typeText}`).join(", ");
          const sigParams = fParams ? (m.paramsText ? `${fParams}, ${m.paramsText}` : fParams) : m.paramsText;
          const retAnn = m.returnTypeText ? `: ${m.returnTypeText}` : "";
          lines.push(`${asyncKw}function ${cls.name}__${m.name}(${sigParams})${retAnn} {\n${body}\n}`);
        }
      }

      // If entryName directly targets a method or getter of this class (and no top-level fn has that name), expose it!
      if (!topLevelFnNames.has(entryName)) {
        const target = cls.methods.get(entryName) ?? cls.getters.get(entryName);
        if (target && !cls.isStateful) {
          const body = rewriteMethodBody(target.body, sf, cls, target);
          // Only include constructor fields actually referenced by the desugared body (dead-field elimination).
          const usedFields = cls.fields.filter((f) => new RegExp(`\\b${fieldVar(f.name)}\\b`).test(body));
          const fParams = usedFields.map((f) => `${fieldVar(f.name)}: ${f.typeText}`).join(", ");
          const sigParams = fParams ? (target.paramsText ? `${fParams}, ${target.paramsText}` : fParams) : target.paramsText;
          const retAnn = target.returnTypeText && target.returnTypeText !== "void" ? `: ${target.returnTypeText}` : "";
          lines.push(`export function ${entryName}(${sigParams})${retAnn} {\n${body}\n}`);
        }
      }

      outParts.push(lines.join("\n\n"));
    } else {
      outParts.push(rewriteTopLevelFunction(stmt, sf, classes));
    }
  }

  return { source: outParts.join("\n\n"), skippedClasses };
}
