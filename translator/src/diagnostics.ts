// Multi-diagnostic AST collector for Reproof's `unverified` verdict.
//
// Unlike `translateSource` (which fails fast on the first TranslateError),
// this collector walks the entire reachable AST of BOTH `before` and `after`
// and reports EVERY unsupported construct, builtin, cross-file/external
// dependency, side effect, and type-boundary assumption.
import ts from "typescript";
import { collectReferencedIds } from "./desugar-classes.js";
import { analyzeForLoop, analyzeWhileLoop } from "./loops.js";

export type DiagnosticCategory =
  | "syntax"
  | "builtin"
  | "dependency"
  | "type-boundary"
  | "effect"
  | "proof-search"
  | "fuzz";

export interface UnverifiedReason {
  side: "before" | "after" | "both";
  category: DiagnosticCategory;
  construct: string;
  message: string;
  location?: string;
}

const SUPPORTED_MATH_METHODS = new Set(["min", "max", "abs", "floor", "ceil", "trunc", "round"]);
const SUPPORTED_PROMISE_METHODS = new Set(["resolve", "reject", "all"]);
const SUPPORTED_OBJECT_METHODS = new Set(["freeze"]);
const SUPPORTED_NUMBER_METHODS = new Set(["isNaN", "isInteger", "isSafeInteger", "isFinite"]);

const SUPPORTED_INSTANCE_METHODS = new Set([
  "toString",
  "padStart",
  "then",
  "catch",
  "map",
  "flatMap",
  "filter",
  "find",
  "findIndex",
  "findLast",
  "some",
  "every",
  "indexOf",
  "reduce",
  "concat",
  "includes",
  "has",
  "charCodeAt",
  "slice",
  "join",
  "trim",
  "trimStart",
  "trimEnd",
  "toLowerCase",
  "toUpperCase",
  "forEach",
  "startsWith",
  "endsWith",
  "split",
  "at",
  "push",
  "splice",
  "test",
  "match",
  "replace",
]);

const UNSUPPORTED_GLOBAL_OBJECTS = new Set([
  "JSON",
  "Date",
  "Reflect",
  "Proxy",
  "Intl",
  "Atomics",
  "WebAssembly",
  "Symbol",
  "console",
  "process",
  "window",
  "document",
  "globalThis",
  "localStorage",
  "sessionStorage",
]);

const UNSUPPORTED_GLOBAL_FNS = new Set([
  "eval",
  "Function",
  "fetch",
  "setTimeout",
  "setInterval",
  "clearTimeout",
  "clearInterval",
  "queueMicrotask",
  "require",
  "parseInt",
  "parseFloat",
  "isNaN",
  "isFinite",
  "encodeURI",
  "decodeURI",
  "encodeURIComponent",
  "decodeURIComponent",
  "atob",
  "btoa",
  "structuredClone",
]);

const SUPPORTED_ERROR_CTORS = new Set(["Error", "TypeError", "RangeError", "SyntaxError"]);

const UNSUPPORTED_CTORS = new Set([
  "Map",
  "WeakMap",
  "WeakSet",
  "Date",
  "RegExp",
  "URL",
  "URLSearchParams",
  "Promise",
  "Proxy",
  "Function",
  "ArrayBuffer",
  "DataView",
  "Int8Array",
  "Uint8Array",
  "Int16Array",
  "Uint16Array",
  "Int32Array",
  "Uint32Array",
  "Float32Array",
  "Float64Array",
  "AbortController",
  "EventEmitter",
]);

const BITWISE_OPS = new Set<ts.SyntaxKind>([
  ts.SyntaxKind.AmpersandToken,
  ts.SyntaxKind.BarToken,
  ts.SyntaxKind.CaretToken,
  ts.SyntaxKind.LessThanLessThanToken,
  ts.SyntaxKind.GreaterThanGreaterThanToken,
  ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken,
  ts.SyntaxKind.AmpersandEqualsToken,
  ts.SyntaxKind.BarEqualsToken,
  ts.SyntaxKind.CaretEqualsToken,
  ts.SyntaxKind.LessThanLessThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
]);

const MUTATING_COMPOUND_OPS = new Set<ts.SyntaxKind>([
  ts.SyntaxKind.EqualsToken,
  ts.SyntaxKind.PlusEqualsToken,
  ts.SyntaxKind.MinusEqualsToken,
  ts.SyntaxKind.AsteriskEqualsToken,
  ts.SyntaxKind.SlashEqualsToken,
  ts.SyntaxKind.PercentEqualsToken,
  ts.SyntaxKind.AsteriskAsteriskEqualsToken,
  ts.SyntaxKind.QuestionQuestionEqualsToken,
  ts.SyntaxKind.BarBarEqualsToken,
  ts.SyntaxKind.AmpersandAmpersandEqualsToken,
]);

interface RawDiagnostic {
  category: DiagnosticCategory;
  construct: string;
  message: string;
  location?: string;
}

function locOf(sf: ts.SourceFile, fileName: string, node: ts.Node): string {
  const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  return `${fileName}:${line + 1}:${character + 1}`;
}

function isSupportedDivisionContext(node: ts.BinaryExpression): boolean {
  let cur: ts.Node = node.parent;
  while (ts.isParenthesizedExpression(cur)) cur = cur.parent;
  if (!ts.isCallExpression(cur) || cur.arguments.length !== 1) return false;
  if (!ts.isPropertyAccessExpression(cur.expression)) return false;
  if (!ts.isIdentifier(cur.expression.expression) || cur.expression.expression.text !== "Math") return false;
  const m = cur.expression.name.text;
  return m === "floor" || m === "ceil" || m === "trunc";
}

function isDirectAwaitPosition(node: ts.AwaitExpression): boolean {
  let p = node.parent;
  while (ts.isParenthesizedExpression(p)) p = p.parent;
  if (ts.isVariableDeclaration(p) && p.initializer === node) return true;
  if (ts.isReturnStatement(p) && p.expression === node) return true;
  if (ts.isArrowFunction(p) && p.body === node) return true;
  if (ts.isConditionalExpression(p) && ts.isVariableDeclaration(p.parent)) return true;
  if (ts.isExpressionStatement(p)) return true;
  return false;
}

function isObjectCreateNullExpr(expr: ts.Expression): boolean {
  let e = expr;
  while (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e)) e = e.expression;
  return (
    ts.isCallExpression(e) &&
    ts.isPropertyAccessExpression(e.expression) &&
    ts.isIdentifier(e.expression.expression) &&
    e.expression.expression.text === "Object" &&
    e.expression.name.text === "create" &&
    e.arguments.length === 1 &&
    e.arguments[0]!.kind === ts.SyntaxKind.NullKeyword
  );
}

function isStaticObjectLiteralExpr(expr: ts.Expression): boolean {
  let e = expr;
  for (;;) {
    if (
      ts.isParenthesizedExpression(e) ||
      ts.isNonNullExpression(e) ||
      ts.isAsExpression(e) ||
      ts.isTypeAssertionExpression(e)
    ) {
      e = e.expression;
      continue;
    }
    if (
      ts.isCallExpression(e) &&
      ts.isPropertyAccessExpression(e.expression) &&
      ts.isIdentifier(e.expression.expression) &&
      e.expression.expression.text === "Object" &&
      e.expression.name.text === "freeze" &&
      e.arguments.length === 1
    ) {
      e = e.arguments[0]!;
      continue;
    }
    break;
  }
  return ts.isObjectLiteralExpression(e);
}

function isSupportedObjectCall(prop: string, node: ts.CallExpression): boolean {
  if (SUPPORTED_OBJECT_METHODS.has(prop)) return true;
  if (prop === "create") return isObjectCreateNullExpr(node);
  if (prop === "assign") {
    return (
      node.arguments.length === 2 &&
      isObjectCreateNullExpr(node.arguments[0]!) &&
      isStaticObjectLiteralExpr(node.arguments[1]!)
    );
  }
  return false;
}

function isDiscriminatedUnion(nonNull: readonly ts.TypeNode[]): boolean {
  if (nonNull.length < 2) return false;
  if (!nonNull.every((p) => ts.isTypeLiteralNode(p))) return false;
  const literals = nonNull as ts.TypeLiteralNode[];
  const getPropName = (m: ts.PropertySignature): string | undefined =>
    ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
  const getTag = (t: ts.TypeNode | undefined): { kind: "Bool" | "String"; key: string } | undefined => {
    if (!t || !ts.isLiteralTypeNode(t)) return undefined;
    if (t.literal.kind === ts.SyntaxKind.TrueKeyword) return { kind: "Bool", key: "true" };
    if (t.literal.kind === ts.SyntaxKind.FalseKeyword) return { kind: "Bool", key: "false" };
    if (ts.isStringLiteral(t.literal)) return { kind: "String", key: t.literal.text };
    return undefined;
  };
  for (const m of literals[0]!.members) {
    if (!ts.isPropertySignature(m) || m.questionToken) continue;
    const name = getPropName(m);
    const firstTag = getTag(m.type);
    if (!name || !firstTag) continue;
    const keys = new Set([firstTag.key]);
    let allMatch = true;
    for (let i = 1; i < literals.length; i++) {
      const prop = literals[i]!.members.find(
        (bm) => ts.isPropertySignature(bm) && !bm.questionToken && getPropName(bm) === name,
      ) as ts.PropertySignature | undefined;
      const tag = prop ? getTag(prop.type) : undefined;
      if (!tag || tag.kind !== firstTag.kind || keys.has(tag.key)) {
        allMatch = false;
        break;
      }
      keys.add(tag.key);
    }
    if (allMatch && (firstTag.kind === "String" || literals.length === 2)) return true;
  }
  return false;
}
function inspectTypeNode(
  t: ts.TypeNode,
  sf: ts.SourceFile,
  fileName: string,
  add: (d: RawDiagnostic) => void,
  allowUnknown = false,
): void {
  const walkType = (n: ts.TypeNode): void => {
    if (n.kind === ts.SyntaxKind.AnyKeyword) {
      add({
        category: "type-boundary",
        construct: "any type",
        message: "uses `any` type, which erases type boundaries required by the Lean model",
        location: locOf(sf, fileName, n),
      });
      return;
    }
    if (n.kind === ts.SyntaxKind.UnknownKeyword) {
      if (!allowUnknown) {
        add({
          category: "type-boundary",
          construct: "unknown type",
          message: "uses `unknown` type, which cannot be mapped to a concrete Lean type",
          location: locOf(sf, fileName, n),
        });
      }
      return;
    }
    if (ts.isIntersectionTypeNode(n)) {
      add({
        category: "type-boundary",
        construct: `intersection type (${n.getText(sf)})`,
        message: `intersection type \`${n.getText(sf)}\` is outside the supported structural type subset`,
        location: locOf(sf, fileName, n),
      });
    }
    const isSupportedTypeofNumberAccess =
      ts.isIndexedAccessTypeNode(n) &&
      n.indexType.kind === ts.SyntaxKind.NumberKeyword &&
      ts.isTypeQueryNode(ts.isParenthesizedTypeNode(n.objectType) ? n.objectType.type : n.objectType);
    if (
      ts.isConditionalTypeNode(n) ||
      ts.isMappedTypeNode(n) ||
      (ts.isIndexedAccessTypeNode(n) && !isSupportedTypeofNumberAccess) ||
      ts.isTemplateLiteralTypeNode(n)
    ) {
      add({
        category: "type-boundary",
        construct: `advanced type (${ts.SyntaxKind[n.kind]})`,
        message: `type-level construct \`${n.getText(sf)}\` is not supported in the Lean subset`,
        location: locOf(sf, fileName, n),
      });
    }
    if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName)) {
      const name = n.typeName.text;
      if (name === "Map" || name === "ReadonlyMap" || name === "WeakMap" || name === "WeakSet") {
        add({
          category: "builtin",
          construct: `${name} type`,
          message: `\`${name}\` collection semantics are not modelled in the Lean subset`,
          location: locOf(sf, fileName, n),
        });
      }
    }
    if (ts.isUnionTypeNode(n)) {
      const nonNull = n.types.filter(
        (p) =>
          p.kind !== ts.SyntaxKind.NullKeyword &&
          p.kind !== ts.SyntaxKind.UndefinedKeyword &&
          !(ts.isLiteralTypeNode(p) && p.literal.kind === ts.SyntaxKind.NullKeyword),
      );
      const allLiterals = nonNull.every((p) => ts.isLiteralTypeNode(p));
      const isSyncAsync =
        nonNull.length === 2 &&
        nonNull.some((p) => ts.isTypeReferenceNode(p) && ts.isIdentifier(p.typeName) && p.typeName.text === "Promise");
      if (nonNull.length > 1 && !allLiterals && !isSyncAsync && !isDiscriminatedUnion(nonNull)) {
        add({
          category: "type-boundary",
          construct: `union type (${n.getText(sf)})`,
          message: `multi-branch union \`${n.getText(sf)}\` is not supported (only nullable T | null | undefined, literal unions, discriminated unions, and T | Promise<T>)`,
          location: locOf(sf, fileName, n),
        });
      }
    }
    ts.forEachChild(n, (c) => {
      if (ts.isTypeNode(c)) walkType(c);
    });
  };
  walkType(t);
}

/** Walk a single file's target entry + transitively reachable declarations and
 *  collect EVERY unsupported construct without stopping at the first error. */
export function collectSingleSideDiagnostics(
  sourceText: string,
  fileName: string,
  entryName: string,
): RawDiagnostic[] {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const diagnostics: RawDiagnostic[] = [];
  const seenKey = new Set<string>();
  const add = (d: RawDiagnostic) => {
    const key = `${d.category}|${d.construct}|${d.message}`;
    if (seenKey.has(key)) return;
    seenKey.add(key);
    diagnostics.push(d);
  };

  // Index top-level declarations, imports, classes, interfaces, type aliases.
  const declsByName = new Map<string, ts.Node[]>();
  const localClassNames = new Set<string>();
  const localFnNames = new Set<string>();
  const localRecordInterfaces = new Set<string>();
  const valueImports = new Map<string, { spec: string; node: ts.Node }>();
  const typeImports = new Map<string, { spec: string; node: ts.Node }>();
  const enumOrNamespaceNames = new Map<string, string>();
  const classNodes = new Map<string, ts.ClassDeclaration>();

  const addDecl = (name: string, node: ts.Node) => {
    const arr = declsByName.get(name);
    if (arr) arr.push(node);
    else declsByName.set(name, [node]);
  };

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "<dynamic>";
      const clause = stmt.importClause;
      if (!clause) continue;
      if (clause.isTypeOnly) {
        if (clause.name) typeImports.set(clause.name.text, { spec, node: stmt });
        if (clause.namedBindings && ts.isNamedImports(clause.namedBindings)) {
          for (const el of clause.namedBindings.elements) typeImports.set(el.name.text, { spec, node: el });
        }
      } else {
        if (clause.name) valueImports.set(clause.name.text, { spec, node: clause.name });
        if (clause.namedBindings) {
          if (ts.isNamedImports(clause.namedBindings)) {
            for (const el of clause.namedBindings.elements) {
              if (el.isTypeOnly) typeImports.set(el.name.text, { spec, node: el });
              else valueImports.set(el.name.text, { spec, node: el });
            }
          } else if (ts.isNamespaceImport(clause.namedBindings)) {
            valueImports.set(clause.namedBindings.name.text, { spec, node: clause.namedBindings });
          }
        }
      }
    } else if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      localFnNames.add(stmt.name.text);
      addDecl(stmt.name.text, stmt);
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name)) {
          if (d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) {
            localFnNames.add(d.name.text);
          }
          addDecl(d.name.text, d);
        }
      }
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      localClassNames.add(stmt.name.text);
      classNodes.set(stmt.name.text, stmt);
      addDecl(stmt.name.text, stmt);
    } else if (ts.isInterfaceDeclaration(stmt)) {
      localRecordInterfaces.add(stmt.name.text);
      addDecl(stmt.name.text, stmt);
    } else if (ts.isTypeAliasDeclaration(stmt)) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isEnumDeclaration(stmt)) {
      enumOrNamespaceNames.set(stmt.name.text, "enum");
      addDecl(stmt.name.text, stmt);
    } else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) {
      enumOrNamespaceNames.set(stmt.name.text, "namespace");
      addDecl(stmt.name.text, stmt);
    }
  }

  // Locate roots for entryName (supports plain top-level fn and ClassName__methodName).
  const rootNames = new Set<string>();
  const targetMethod = entryName.includes("__") ? entryName.split("__") : null;
  let rootNodes: ts.Node[] = [];
  if (targetMethod && classNodes.has(targetMethod[0]!)) {
    const cls = classNodes.get(targetMethod[0]!)!;
    rootNames.add(targetMethod[0]!);
    const memberName = targetMethod.slice(1).join("__");
    const matchingMember = cls.members.find((m) => {
      if (
        (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m) || ts.isPropertyDeclaration(m)) &&
        m.name &&
        ts.isIdentifier(m.name)
      ) {
        return m.name.text === memberName;
      }
      return false;
    });
    if (!matchingMember) {
      if (cls.typeParameters?.length) {
        add({
          category: "syntax",
          construct: `generic class ${cls.name?.text ?? ""}`,
          message: `generic class '${cls.name?.text ?? ""}' is not supported in the Lean subset`,
          location: locOf(sf, fileName, cls),
        });
      }
      if (cls.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)) {
        add({
          category: "syntax",
          construct: `class extends (${cls.name?.text ?? ""})`,
          message: `class inheritance (\`extends\`) on '${cls.name?.text ?? ""}' is not supported in the Lean subset`,
          location: locOf(sf, fileName, cls),
        });
      }
    }
    rootNodes = matchingMember ? [matchingMember] : [cls];
  } else if (entryName === "<module-top-level>") {
    rootNodes = [...sf.statements];
  } else {
    rootNames.add(entryName);
    rootNodes = declsByName.get(entryName) ?? [];
  }

  // Expand transitive reachability across in-file declarations.
  const visitedDecls = new Set<string>(rootNames);
  const nodesToWalk: ts.Node[] = [...rootNodes];
  const queue: ts.Node[] = [...rootNodes];
  while (queue.length > 0) {
    const cur = queue.pop()!;
    const refs = collectReferencedIds(cur);
    for (const ref of refs) {
      if (visitedDecls.has(ref)) continue;
      if (declsByName.has(ref)) {
        visitedDecls.add(ref);
        const decls = declsByName.get(ref)!;
        for (const d of decls) {
          nodesToWalk.push(d);
          queue.push(d);
        }
      }
    }
  }

  // Check recursion among reachable local functions.
  const callGraph = new Map<string, Set<string>>();
  for (const name of visitedDecls) {
    if (!localFnNames.has(name)) continue;
    const refs = new Set<string>();
    for (const d of declsByName.get(name) ?? []) {
      for (const r of collectReferencedIds(d)) {
        if (localFnNames.has(r)) refs.add(r);
      }
    }
    callGraph.set(name, refs);
  }
  const color = new Map<string, number>();
  const detectCycle = (u: string, stack: string[]) => {
    color.set(u, 1);
    for (const v of callGraph.get(u) ?? []) {
      if (color.get(v) === 1) {
        const idx = stack.indexOf(v);
        const cycle = [...stack.slice(idx >= 0 ? idx : 0), v].join(" -> ");
        add({
          category: "syntax",
          construct: `recursion (${cycle})`,
          message: `recursive call cycle (${cycle}) is not supported in the Lean subset`,
        });
      } else if (!color.has(v)) {
        detectCycle(v, [...stack, v]);
      }
    }
    color.set(u, 2);
  };
  for (const fnName of callGraph.keys()) {
    if (!color.has(fnName)) detectCycle(fnName, [fnName]);
  }

  const hasReachableTryOrThrow = (() => {
    let found = false;
    const scan = (n: ts.Node): void => {
      if (found) return;
      if (ts.isTryStatement(n) || ts.isThrowStatement(n)) { found = true; return; }
      n.forEachChild(scan);
    };
    for (const n of nodesToWalk) scan(n);
    return found;
  })();

  // Track variable types & freshly-allocated local arrays per scope (best-effort).
  const walkNode = (
    node: ts.Node,
    inLoop: boolean,
    inClass: boolean,
    inAsync: boolean,
    paramNames: ReadonlySet<string>,
    localArrays: ReadonlySet<string>,
    varTypeNames: ReadonlyMap<string, string>,
  ): void => {
    // 1. Statements
    if (ts.isTryStatement(node)) {
      if (node.finallyBlock) {
        add({
          category: "syntax",
          construct: "try/finally",
          message: "`finally` cleanup blocks are not modelled in the Lean subset",
          location: locOf(sf, fileName, node.finallyBlock),
        });
      }
      if (!node.catchClause) {
        add({
          category: "syntax",
          construct: "try without catch",
          message: "`try` without `catch` is not supported in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      }
      if (inAsync) {
        add({
          category: "syntax",
          construct: "async try/catch",
          message: "`try/catch` inside `async` functions is not yet modelled in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      }
      if (inLoop) {
        add({
          category: "syntax",
          construct: "try/catch in loop",
          message: "`try/catch` inside loops is not yet modelled in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      }
      if (node.catchClause?.variableDeclaration && !ts.isIdentifier(node.catchClause.variableDeclaration.name)) {
        add({
          category: "syntax",
          construct: "catch destructuring",
          message: "destructured `catch` bindings are not supported in the Lean subset",
          location: locOf(sf, fileName, node.catchClause.variableDeclaration),
        });
      }
      if (node.catchClause?.variableDeclaration?.type) {
        inspectTypeNode(node.catchClause.variableDeclaration.type, sf, fileName, add, true);
      }
    } else if (ts.isThrowStatement(node)) {
      if (inAsync) {
        add({
          category: "syntax",
          construct: "async throw",
          message: "`throw` inside `async` functions is not yet modelled in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      }
      if (inLoop) {
        add({
          category: "syntax",
          construct: "throw in loop",
          message: "`throw` inside loops is not yet modelled in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      }
    } else if (ts.isWhileStatement(node)) {
      const analyzed = analyzeWhileLoop(node);
      if (!analyzed.ok) {
        add({
          category: "syntax",
          construct: "while loop",
          message: `${analyzed.reason} (only exact-bounded monotonic \`while\` loops are supported)`,
          location: locOf(sf, fileName, node),
        });
      }
    } else if (ts.isDoStatement(node)) {
      add({
        category: "syntax",
        construct: "do-while loop",
        message: "`do ... while` loops are not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isForInStatement(node)) {
      add({
        category: "syntax",
        construct: "for-in loop",
        message: "`for ... in` property enumeration depends on prototype/key-order semantics and is not supported",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isForStatement(node)) {
      const analyzed = analyzeForLoop(node);
      if (!analyzed.ok) {
        add({
          category: "syntax",
          construct: "unstructured for loop",
          message: analyzed.reason,
          location: locOf(sf, fileName, node),
        });
      }
    } else if (ts.isBreakStatement(node) && node.label) {
      add({
        category: "syntax",
        construct: "labeled break",
        message: "labeled `break` is not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isContinueStatement(node) && node.label) {
      add({
        category: "syntax",
        construct: "labeled continue",
        message: "labeled `continue` is not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isWithStatement(node)) {
      add({
        category: "syntax",
        construct: "with statement",
        message: "`with` dynamic scoping is not supported",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isLabeledStatement(node)) {
      add({
        category: "syntax",
        construct: "labeled statement",
        message: "labeled statements / labeled jumps are not supported",
        location: locOf(sf, fileName, node),
      });
    } else if (node.kind === ts.SyntaxKind.DebuggerStatement) {
      add({
        category: "syntax",
        construct: "debugger",
        message: "`debugger` statement is not supported",
        location: locOf(sf, fileName, node),
      });
    }

    // 2. Function / method signatures & type-boundary checks
    if (
      ts.isFunctionDeclaration(node) ||
      ts.isMethodDeclaration(node) ||
      ts.isArrowFunction(node) ||
      ts.isFunctionExpression(node)
    ) {
      if (node.asteriskToken) {
        add({
          category: "syntax",
          construct: "generator function",
          message: "generator functions (`function*`) are not supported in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      }
      if (node.typeParameters?.length && !ts.isArrowFunction(node)) {
        add({
          category: "type-boundary",
          construct: "generic function",
          message: `generic type parameters \`<${node.typeParameters.map((tp) => tp.name.text).join(", ")}>\` are not supported in the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      }
      const nextParams = new Set(paramNames);
      const nextVarTypes = new Map(varTypeNames);
      const nextLocalArrays = new Set(localArrays);
      const isTopOrMethod = ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node) || rootNodes.includes(node);
      for (const p of node.parameters) {
        if (p.dotDotDotToken) {
          add({
            category: "syntax",
            construct: "rest parameter",
            message: `rest parameter \`...${p.name.getText(sf)}\` is not supported in the Lean subset`,
            location: locOf(sf, fileName, p),
          });
        }
        if (ts.isIdentifier(p.name)) {
          nextParams.add(p.name.text);
          if (p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName)) {
            nextVarTypes.set(p.name.text, p.type.typeName.text);
          }
        }
        if (p.type) {
          inspectTypeNode(p.type, sf, fileName, add, hasReachableTryOrThrow);
        } else if (isTopOrMethod) {
          const init = p.initializer;
          const hasInferableDefault =
            init !== undefined &&
            (ts.isNumericLiteral(init) ||
              ts.isBigIntLiteral(init) ||
              (ts.isPrefixUnaryExpression(init) &&
                init.operator === ts.SyntaxKind.MinusToken &&
                (ts.isNumericLiteral(init.operand) || ts.isBigIntLiteral(init.operand))) ||
              ts.isStringLiteral(init) ||
              ts.isNoSubstitutionTemplateLiteral(init) ||
              init.kind === ts.SyntaxKind.TrueKeyword ||
              init.kind === ts.SyntaxKind.FalseKeyword);
          if (!hasInferableDefault) {
            add({
              category: "type-boundary",
              construct: `untyped parameter '${p.name.getText(sf)}'`,
              message: `parameter '${p.name.getText(sf)}' lacks an explicit TypeScript type annotation`,
              location: locOf(sf, fileName, p),
            });
          }
        }
      }
      if (node.type) inspectTypeNode(node.type, sf, fileName, add, hasReachableTryOrThrow);

      // Scan local variable declarations in this function body for array/type tracking.
      if (node.body) {
        const collectLocalDecls = (inner: ts.Node) => {
          if (
            inner !== node &&
            (ts.isFunctionDeclaration(inner) || ts.isArrowFunction(inner) || ts.isFunctionExpression(inner))
          ) {
            return;
          }
          if (ts.isVariableDeclaration(inner)) {
            if (ts.isArrayBindingPattern(inner.name)) {
              for (const el of inner.name.elements) {
                if (ts.isBindingElement(el) && el.dotDotDotToken && ts.isIdentifier(el.name)) {
                  nextLocalArrays.add(el.name.text);
                }
              }
            }
          }
          if (ts.isVariableDeclaration(inner) && ts.isIdentifier(inner.name)) {
            if (inner.initializer && ts.isArrayLiteralExpression(inner.initializer)) {
              nextLocalArrays.add(inner.name.text);
            }
            if (inner.type) {
              inspectTypeNode(inner.type, sf, fileName, add, hasReachableTryOrThrow);
              if (ts.isTypeReferenceNode(inner.type) && ts.isIdentifier(inner.type.typeName)) {
                nextVarTypes.set(inner.name.text, inner.type.typeName.text);
              }
            }
            if (
              inner.initializer &&
              ts.isNewExpression(inner.initializer) &&
              ts.isIdentifier(inner.initializer.expression)
            ) {
              nextVarTypes.set(inner.name.text, inner.initializer.expression.text);
            }
          }
          ts.forEachChild(inner, collectLocalDecls);
        };
        collectLocalDecls(node.body);
        const fnIsAsync = Boolean(ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword));
        walkNode(node.body, false, inClass || ts.isMethodDeclaration(node), fnIsAsync, nextParams, nextLocalArrays, nextVarTypes);
      }
      return;
    }

    // 3. Classes
    if (ts.isClassExpression(node)) {
      add({
        category: "syntax",
        construct: "class expression",
        message: "inline class expressions are not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    }
    if (ts.isClassDeclaration(node)) {
      if (node.typeParameters?.length) {
        add({
          category: "syntax",
          construct: `generic class ${node.name?.text ?? ""}`,
          message: `generic class '${node.name?.text ?? ""}' is not supported in the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      }
      if (node.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)) {
        add({
          category: "syntax",
          construct: `class extends (${node.name?.text ?? ""})`,
          message: `class inheritance (\`extends\`) is not supported in the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      }
      const clsVarTypes = new Map(varTypeNames);
      for (const m of node.members) {
        if (ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.type && ts.isTypeReferenceNode(m.type) && ts.isIdentifier(m.type.typeName)) {
          clsVarTypes.set(`this.${m.name.text}`, m.type.typeName.text);
        } else if (ts.isConstructorDeclaration(m)) {
          for (const p of m.parameters) {
            if (ts.isIdentifier(p.name) && p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName)) {
              clsVarTypes.set(`this.${p.name.text}`, p.type.typeName.text);
            }
          }
        }
      }
      ts.forEachChild(node, (c) => walkNode(c, false, true, false, paramNames, localArrays, clsVarTypes));
      return;
    }

    // 4. Expressions
    if (ts.isYieldExpression(node)) {
      add({
        category: "syntax",
        construct: "yield",
        message: "`yield` expressions are not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isDeleteExpression(node)) {
      add({
        category: "effect",
        construct: "delete operator",
        message: "`delete` property mutation is not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isTypeOfExpression(node)) {
      add({
        category: "syntax",
        construct: "typeof",
        message: "runtime `typeof` inspection is not modelled in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isVoidExpression(node)) {
      add({
        category: "syntax",
        construct: "void expression",
        message: "`void` operator expression is not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isRegularExpressionLiteral(node)) {
      const lastSlash = node.text.lastIndexOf("/");
      const flags = lastSlash > 0 ? node.text.slice(lastSlash + 1) : "";
      if (flags.includes("y")) {
        add({
          category: "builtin",
          construct: `RegExp (${node.text})`,
          message: `sticky regular expression literal \`${node.text}\` mutates lastIndex and is not modelled in the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      }
    } else if (ts.isAwaitExpression(node) && !isDirectAwaitPosition(node)) {
      add({
        category: "syntax",
        construct: "inline await",
        message: "inline `await` inside subexpressions is not supported (must be extracted to `const x = await ...;` or `return await ...;`)",
        location: locOf(sf, fileName, node),
      });
    } else if (node.kind === ts.SyntaxKind.ThisKeyword && !inClass) {
      add({
        category: "type-boundary",
        construct: "dynamic `this`",
        message: "`this` binding outside a desugarable local class is not supported",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isNumericLiteral(node)) {
      const val = Number(node.text);
      if (!Number.isInteger(val)) {
        add({
          category: "type-boundary",
          construct: `float literal ${node.text}`,
          message: `non-integer float literal \`${node.text}\` is outside the mathematical Int model (use JS differential fuzzing for IEEE-754 floats)`,
          location: locOf(sf, fileName, node),
        });
      }
    } else if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.TildeToken) {
      add({
        category: "syntax",
        construct: "bitwise ~",
        message: "bitwise NOT (`~`) is not supported in the Lean subset",
        location: locOf(sf, fileName, node),
      });
    } else if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind;
      if (op === ts.SyntaxKind.InstanceOfKeyword) {
        if (!(ts.isIdentifier(node.right) && node.right.text === "Error")) {
          add({
            category: "syntax",
            construct: "instanceof",
            message: "runtime `instanceof` prototype check is not modelled in the Lean subset (only `instanceof Error`)",
            location: locOf(sf, fileName, node),
          });
        }
      } else if (op === ts.SyntaxKind.AsteriskAsteriskToken) {
        add({
          category: "syntax",
          construct: "exponentiation (**)",
          message: "exponentiation operator (`**`) is not supported in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      } else if (BITWISE_OPS.has(op)) {
        add({
          category: "syntax",
          construct: `bitwise operator (${node.operatorToken.getText(sf)})`,
          message: `bitwise operator \`${node.operatorToken.getText(sf)}\` is not supported in the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      } else if (op === ts.SyntaxKind.SlashToken && !isSupportedDivisionContext(node)) {
        add({
          category: "type-boundary",
          construct: "division (/)",
          message: "floating-point division (`/`) outside `Math.floor`/`Math.ceil`/`Math.trunc` is outside the Int model",
          location: locOf(sf, fileName, node),
        });
      } else if (op === ts.SyntaxKind.PercentToken) {
        const rhs = node.right;
        const isNonZeroLiteral = ts.isNumericLiteral(rhs) && Number.isInteger(Number(rhs.text)) && Number(rhs.text) !== 0;
        if (!isNonZeroLiteral) {
          add({
            category: "type-boundary",
            construct: "dynamic modulo (%)",
            message: "modulo (`%`) with a variable or zero divisor is not supported in the Lean subset",
            location: locOf(sf, fileName, node),
          });
        }
      } else if (MUTATING_COMPOUND_OPS.has(op)) {
        if (ts.isPropertyAccessExpression(node.left)) {
          if (!(inClass && node.left.expression.kind === ts.SyntaxKind.ThisKeyword)) {
            add({
              category: "effect",
              construct: `property mutation (${node.left.getText(sf)})`,
              message: `mutating object property \`${node.left.getText(sf)}\` is not supported in the pure Lean subset`,
              location: locOf(sf, fileName, node),
            });
          }
        } else if (ts.isElementAccessExpression(node.left)) {
          add({
            category: "effect",
            construct: `index mutation (${node.left.getText(sf)})`,
            message: `in-place index assignment \`${node.left.getText(sf)}\` is not supported in the pure Lean subset`,
            location: locOf(sf, fileName, node),
          });
        }
      }
    } else if (ts.isNewExpression(node)) {
      const ctorName = ts.isIdentifier(node.expression) ? node.expression.text : node.expression.getText(sf);
      if (ctorName === "Set") {
        // Supported when translating `new Set(arr)`
      } else if (SUPPORTED_ERROR_CTORS.has(ctorName)) {
        if ((node.arguments?.length ?? 0) > 1) {
          add({
            category: "builtin",
            construct: `new ${ctorName}(..., options)`,
            message: `\`new ${ctorName}(...)\` with options/cause arguments is not modelled in the Lean subset`,
            location: locOf(sf, fileName, node),
          });
        }
      } else if (UNSUPPORTED_CTORS.has(ctorName)) {
        add({
          category: "builtin",
          construct: `new ${ctorName}()`,
          message: `built-in constructor \`new ${ctorName}(...)\` is not modelled in the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      } else if (valueImports.has(ctorName)) {
        const imp = valueImports.get(ctorName)!;
        add({
          category: "dependency",
          construct: `new ${ctorName}() from '${imp.spec}'`,
          message: `instantiating external class \`${ctorName}\` imported from '${imp.spec}' is not supported`,
          location: locOf(sf, fileName, node),
        });
      } else if (!localClassNames.has(ctorName)) {
        add({
          category: "dependency",
          construct: `new ${ctorName}()`,
          message: `constructor \`new ${ctorName}(...)\` is outside the Lean subset`,
          location: locOf(sf, fileName, node),
        });
      }
    } else if (ts.isCallExpression(node)) {
      for (const arg of node.arguments) {
        if (ts.isSpreadElement(arg)) {
          add({
            category: "syntax",
            construct: "spread call argument",
            message: `spread call argument \`...${arg.expression.getText(sf)}\` is not supported in the Lean subset`,
            location: locOf(sf, fileName, arg),
          });
        }
      }
      if (node.expression.kind === ts.SyntaxKind.ImportKeyword) {
        add({
          category: "dependency",
          construct: "dynamic import()",
          message: "dynamic `import()` is not supported in the Lean subset",
          location: locOf(sf, fileName, node),
        });
      } else if (ts.isIdentifier(node.expression)) {
        const fnName = node.expression.text;
        if (UNSUPPORTED_GLOBAL_FNS.has(fnName)) {
          add({
            category: "builtin",
            construct: `${fnName}()`,
            message: `runtime global \`${fnName}()\` is not modelled in the Lean subset`,
            location: locOf(sf, fileName, node),
          });
        } else if (valueImports.has(fnName)) {
          const imp = valueImports.get(fnName)!;
          add({
            category: "dependency",
            construct: `external call ${fnName}() from '${imp.spec}'`,
            message: `calls imported function \`${fnName}\` from '${imp.spec}' (requires library inference or manual boundary contract)`,
            location: locOf(sf, fileName, node),
          });
        }
      } else if (ts.isPropertyAccessExpression(node.expression)) {
        const recv = node.expression.expression;
        const prop = node.expression.name.text;
        const recvIdent = ts.isIdentifier(recv) ? recv.text : undefined;

        if (recvIdent && UNSUPPORTED_GLOBAL_OBJECTS.has(recvIdent)) {
          add({
            category: "builtin",
            construct: `${recvIdent}.${prop}()`,
            message: `built-in/global call \`${recvIdent}.${prop}()\` is not modelled in the Lean subset`,
            location: locOf(sf, fileName, node),
          });
        } else if (recvIdent === "Math") {
          if (!SUPPORTED_MATH_METHODS.has(prop)) {
            add({
              category: "builtin",
              construct: `Math.${prop}()`,
              message: `\`Math.${prop}()\` is not supported in the Lean Int subset`,
              location: locOf(sf, fileName, node),
            });
          } else if (prop === "round" && node.arguments.length === 1 && ts.isBinaryExpression(node.arguments[0]!)) {
            add({
              category: "builtin",
              construct: "Math.round(a / b)",
              message: "`Math.round(a / b)` is not supported in the Lean Int subset",
              location: locOf(sf, fileName, node),
            });
          }
        } else if (recvIdent === "Promise") {
          if (!SUPPORTED_PROMISE_METHODS.has(prop)) {
            add({
              category: "builtin",
              construct: `Promise.${prop}()`,
              message: `\`Promise.${prop}()\` is not supported (only resolve, reject, all)`,
              location: locOf(sf, fileName, node),
            });
          }
        } else if (recvIdent === "Object") {
          if (!isSupportedObjectCall(prop, node)) {
            add({
              category: "builtin",
              construct: `Object.${prop}()`,
              message: `\`Object.${prop}()\` reflection/mutation helper is not modelled in the Lean subset`,
              location: locOf(sf, fileName, node),
            });
          }
        } else if (recvIdent === "Number") {
          if (!SUPPORTED_NUMBER_METHODS.has(prop)) {
            add({
              category: "builtin",
              construct: `Number.${prop}()`,
              message: `\`Number.${prop}()\` is not supported in the Lean subset`,
              location: locOf(sf, fileName, node),
            });
          }
        } else if (recvIdent === "Array") {
          add({
            category: "builtin",
            construct: `Array.${prop}()`,
            message: `\`Array.${prop}()\` is not supported in the Lean subset`,
            location: locOf(sf, fileName, node),
          });
        } else if (recvIdent && valueImports.has(recvIdent)) {
          const imp = valueImports.get(recvIdent)!;
          add({
            category: "dependency",
            construct: `external method ${recvIdent}.${prop}()`,
            message: `calls method \`${recvIdent}.${prop}()\` on external import from '${imp.spec}'`,
            location: locOf(sf, fileName, node),
          });
        } else if (recvIdent && (prop === "push" || prop === "splice") && paramNames.has(recvIdent) && !localArrays.has(recvIdent)) {
          add({
            category: "effect",
            construct: `parameter mutation ${recvIdent}.${prop}()`,
            message: `calling \`${recvIdent}.${prop}()\` mutates caller-owned parameter array '${recvIdent}'`,
            location: locOf(sf, fileName, node),
          });
        } else {
          const recvKey = recvIdent
            ? recvIdent
            : ts.isPropertyAccessExpression(recv) && recv.expression.kind === ts.SyntaxKind.ThisKeyword
              ? `this.${recv.name.text}`
              : undefined;
          const recvTypeName = recvKey ? varTypeNames.get(recvKey) : undefined;
          const isMapLike = recvTypeName === "Map" || recvTypeName === "WeakMap" || recvTypeName === "WeakSet";
          const isExternalTypedObj =
            recvTypeName !== undefined &&
            !localClassNames.has(recvTypeName) &&
            !localRecordInterfaces.has(recvTypeName) &&
            (typeImports.has(recvTypeName) || valueImports.has(recvTypeName) || UNSUPPORTED_CTORS.has(recvTypeName));

          if (isMapLike) {
            add({
              category: "builtin",
              construct: `${recvTypeName}.${prop}()`,
              message: `\`${recvTypeName}.${prop}()\` on \`${recvKey ?? recv.getText(sf)}\` is not modelled in the Lean subset`,
              location: locOf(sf, fileName, node),
            });
          } else if (isExternalTypedObj && !(typeImports.has(recvTypeName!) && !valueImports.has(recvTypeName!) && SUPPORTED_INSTANCE_METHODS.has(prop))) {
            const imp = typeImports.get(recvTypeName!) ?? valueImports.get(recvTypeName!);
            const fromNote = imp ? ` (from '${imp.spec}')` : "";
            add({
              category: "dependency",
              construct: `external class method ${recvTypeName}.${prop}()`,
              message: `calls external class/object method \`${recvKey ?? recv.getText(sf)}.${prop}()\` on \`${recvTypeName}\`${fromNote}`,
              location: locOf(sf, fileName, node),
            });
          } else if (
            !SUPPORTED_INSTANCE_METHODS.has(prop) &&
            !(inClass && recv.kind === ts.SyntaxKind.ThisKeyword) &&
            !(recvIdent && localClassNames.has(recvIdent)) &&
            !(recvTypeName && (localClassNames.has(recvTypeName) || localRecordInterfaces.has(recvTypeName)))
          ) {
            add({
              category: "builtin",
              construct: `method .${prop}()`,
              message: `method \`.${prop}()\` on \`${recv.getText(sf)}\` is not supported in the Lean subset`,
              location: locOf(sf, fileName, node),
            });
          }
        }
      }
    } else if (ts.isIdentifier(node)) {
      const parent = node.parent;
      const isPropName = ts.isPropertyAccessExpression(parent) && parent.name === node;
      const isDeclName =
        (ts.isVariableDeclaration(parent) || ts.isParameter(parent) || ts.isPropertyAssignment(parent)) &&
        parent.name === node;
      if (!isPropName && !isDeclName) {
        if (enumOrNamespaceNames.has(node.text)) {
          const kind = enumOrNamespaceNames.get(node.text)!;
          add({
            category: "syntax",
            construct: `${kind} '${node.text}'`,
            message: `references ${kind} '${node.text}', which is not supported in the Lean subset`,
            location: locOf(sf, fileName, node),
          });
        }
      }
    }

    const childInLoop =
      inLoop ||
      ts.isForStatement(node) ||
      ts.isForOfStatement(node) ||
      ts.isWhileStatement(node) ||
      ts.isDoStatement(node);
    // Switch resets `break` context so `break` inside switch is not flagged as a loop break.
    const nextInLoop = ts.isSwitchStatement(node) ? false : childInLoop;
    ts.forEachChild(node, (c) => walkNode(c, nextInLoop, inClass, inAsync, paramNames, localArrays, varTypeNames));
  };

  const initialVarTypes = new Map<string, string>();
  if (targetMethod && classNodes.has(targetMethod[0]!)) {
    const cls = classNodes.get(targetMethod[0]!)!;
    for (const m of cls.members) {
      if (ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.type && ts.isTypeReferenceNode(m.type) && ts.isIdentifier(m.type.typeName)) {
        initialVarTypes.set(`this.${m.name.text}`, m.type.typeName.text);
      } else if (ts.isConstructorDeclaration(m)) {
        for (const p of m.parameters) {
          if (ts.isIdentifier(p.name) && p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName)) {
            initialVarTypes.set(`this.${p.name.text}`, p.type.typeName.text);
          }
        }
      }
    }
  }
  for (const n of nodesToWalk) {
    walkNode(n, false, targetMethod !== null, false, new Set(), new Set(), initialVarTypes);
  }

  return diagnostics;
}

function classifyTranslateError(msg: string): { category: DiagnosticCategory; construct: string } {
  const lower = msg.toLowerCase();
  if (lower.includes("import") || lower.includes("inferred") || lower.includes("module") || lower.includes("package")) {
    return { category: "dependency", construct: "external dependency / library inference" };
  }
  if (lower.includes("truthiness") || lower.includes("type") || lower.includes("annotated") || lower.includes("float") || lower.includes("non-integer")) {
    return { category: "type-boundary", construct: "type-boundary constraint" };
  }
  if (lower.includes("mutate") || lower.includes("reassign") || lower.includes("push") || lower.includes("splice")) {
    return { category: "effect", construct: "state/mutation constraint" };
  }
  return { category: "syntax", construct: "translator subset restriction" };
}

function normalizeErrorTail(msg: string): string {
  return msg.replace(/^[^:\s]+:\d+:\d+:\s*/, "").replace(/\s*\[[A-Za-z0-9_]+\]\s*$/, "").trim();
}

export interface ExtraDiagnosticsContext {
  beforeTranslateError?: string;
  afterTranslateError?: string;
  proofNote?: string;
  fuzzError?: string;
}

/** Collect ALL itemized reasons why Reproof could not prove or disprove a pair.
 *  Combines full AST walks of BOTH `before` and `after` with any translator,
 *  proof-search, and fuzz diagnostics (deduplicated). */
export function collectUnverifiedDiagnostics(
  beforeText: string | null,
  afterText: string | null,
  beforeName: string,
  afterName: string,
  beforeEntry: string,
  afterEntry = beforeEntry,
  extra: ExtraDiagnosticsContext = {},
): UnverifiedReason[] {
  const beforeRaw = beforeText ? collectSingleSideDiagnostics(beforeText, beforeName, beforeEntry) : [];
  const afterRaw = afterText ? collectSingleSideDiagnostics(afterText, afterName, afterEntry) : [];

  const merged = new Map<string, UnverifiedReason>();
  const upsert = (side: "before" | "after" | "both", d: RawDiagnostic) => {
    const key = `${d.category}|${d.construct}`;
    const existing = merged.get(key);
    if (existing) {
      if (existing.side !== side) existing.side = "both";
      return;
    }
    merged.set(key, {
      side,
      category: d.category,
      construct: d.construct,
      message: d.message,
      location: d.location,
    });
  };

  for (const d of beforeRaw) upsert("before", d);
  for (const d of afterRaw) upsert("after", d);

  const alreadyCovered = (errMsg: string): boolean => {
    const norm = normalizeErrorTail(errMsg).toLowerCase();
    for (const r of merged.values()) {
      const c = r.construct.toLowerCase();
      const m = r.message.toLowerCase();
      if (norm.includes(c) || m.includes(norm)) return true;
      if ((c === "try/catch" || c === "try/finally" || c === "async try/catch" || c === "try/catch in loop") && (norm.includes("try") || norm.includes("finally"))) return true;
      if (c.startsWith("new ") && norm.includes("new")) return true;
      if (c.includes("json.") && norm.includes("json")) return true;
      if (c.includes("map") && norm.includes("map")) return true;
    }
    return false;
  };

  const addTranslateErr = (side: "before" | "after", errMsg: string | undefined) => {
    if (!errMsg) return;
    if (alreadyCovered(errMsg)) return;
    const { category, construct } = classifyTranslateError(errMsg);
    const clean = normalizeErrorTail(errMsg);
    const key = `${category}|translate|${clean}`;
    const existing = merged.get(key);
    if (existing) {
      if (existing.side !== side) existing.side = "both";
      return;
    }
    merged.set(key, {
      side,
      category,
      construct,
      message: clean,
    });
  };

  addTranslateErr("before", extra.beforeTranslateError);
  addTranslateErr("after", extra.afterTranslateError);

  if (extra.proofNote) {
    merged.set(`proof-search|${extra.proofNote}`, {
      side: "both",
      category: "proof-search",
      construct: "Lean proof search",
      message: extra.proofNote,
    });
  }

  if (extra.fuzzError) {
    merged.set(`fuzz|${extra.fuzzError}`, {
      side: "both",
      category: "fuzz",
      construct: "JS differential fuzzing",
      message: `JS differential fuzzer could not run: ${extra.fuzzError}`,
    });
  }

  return [...merged.values()];
}
