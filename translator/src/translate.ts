// TS-subset -> Lean translator.
//
// Deliberately small and strict: anything outside the documented v1 subset
// is a TranslateError, never a silent mistranslation.
//
// Subset (see README for the full table):
//   - top-level function declarations / const arrow functions, no imports
//   - params and returns annotated `number` (-> Lean Int) or `boolean` (-> Bool)
//   - bodies: const/let declarations with initializers, return, if/else, blocks
//   - expressions: integer literals, true/false, identifiers, + - * ! unary -,
//     comparisons, equality, && ||, ternary, calls to sibling functions
//   - no mutation, closures, recursion, floats, /, %, strings, arrays, objects
import ts from "typescript";

export type LeanType = "Int" | "Bool";

export interface ParamMeta {
  tsName: string;
  leanName: string;
  type: LeanType;
}

export interface FnMeta {
  tsName: string;
  /** Full Lean name, including the old_/new_ prefix. */
  leanName: string;
  params: ParamMeta[];
  returnType: LeanType;
}

export interface TranslatedUnit {
  prefix: string;
  /** Functions in dependency (callee-first) emission order. */
  functions: FnMeta[];
  entry: FnMeta;
  defsCode: string;
}

export class TranslateError extends Error {}

const LEAN_KEYWORDS = new Set([
  "def", "let", "in", "match", "if", "then", "else", "type", "theorem",
  "example", "lemma", "instance", "class", "structure", "inductive",
  "namespace", "open", "variable", "variables", "axiom", "constant",
  "opaque", "partial", "mutual", "where", "with", "do", "for", "return",
  "try", "catch", "throw", "unfold", "simp", "intro", "exact", "apply",
]);

export function leanIdent(tsName: string): string {
  let name = tsName.replace(/[^A-Za-z0-9_']/g, "_");
  if (/^[0-9]/.test(name) || name.startsWith("_")) name = `v_${name}`;
  if (LEAN_KEYWORDS.has(name)) name = `${name}_ts`;
  return name;
}

interface TypedExpr {
  code: string;
  type: LeanType;
}

interface FnLike {
  name: string;
  params: readonly ts.ParameterDeclaration[];
  body: ts.Block | ts.Expression;
  returnTypeNode: ts.TypeNode | undefined;
  node: ts.Node;
}

export function translateSource(
  sourceText: string,
  fileName: string,
  prefix: "old_" | "new_",
  entryName: string,
): TranslatedUnit {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const fail = (node: ts.Node, msg: string): never => {
    const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf));
    throw new TranslateError(
      `${fileName}:${line + 1}:${character + 1}: ${msg} [${ts.SyntaxKind[node.kind]}]`,
    );
  };
  const asIdent = (node: ts.Node, at: ts.Node, msg: string): ts.Identifier => {
    if (!ts.isIdentifier(node)) return fail(at, msg);
    return node;
  };

  // ---- collect top-level functions ----------------------------------------
  const fnLikes = new Map<string, FnLike>();
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt)) {
      const fname = stmt.name;
      if (!fname) return fail(stmt, "anonymous functions are not supported");
      const fbody = stmt.body;
      if (!fbody) return fail(stmt, "function without a body");
      register(fnLikes, fname.text, stmt.parameters, fbody, stmt.type, stmt, fail);
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        const dname = asIdent(decl.name, decl, "destructuring declarations are not supported");
        const init = decl.initializer;
        if (!init) return fail(decl, "top-level variables are not supported; only functions (the values being proved about)");
        if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) {
          return fail(decl, "top-level variables are not supported; only functions (the values being proved about)");
        }
        register(fnLikes, dname.text, init.parameters, init.body, init.type, decl, fail);
      }
    } else if (stmt.kind !== ts.SyntaxKind.EmptyStatement) {
      fail(stmt, "unsupported top-level statement; reproof v1 files contain only function declarations");
    }
  }
  if (!fnLikes.has(entryName)) {
    throw new TranslateError(
      `${fileName}: entry function '${entryName}' not found (defined: ${[...fnLikes.keys()].join(", ") || "none"})`,
    );
  }

  // ---- signatures ----------------------------------------------------------
  const annotationType = (node: ts.TypeNode | undefined, what: string, at: ts.Node): LeanType | undefined => {
    if (!node) return undefined;
    if (node.kind === ts.SyntaxKind.NumberKeyword) return "Int";
    if (node.kind === ts.SyntaxKind.BooleanKeyword) return "Bool";
    return fail(at, `${what} must be annotated ': number' or ': boolean' in v1 (got ${node.getText(sf)})`);
  };

  interface Sig { params: ParamMeta[]; annotatedReturn: LeanType | undefined; returnType?: LeanType }
  const sigs = new Map<string, Sig>();
  for (const [name, fn] of fnLikes) {
    const params: ParamMeta[] = fn.params.map((p) => {
      const pName = asIdent(p.name, p, `parameter of '${name}' must be a plain identifier`);
      if (p.dotDotDotToken) fail(p, `rest parameters are not supported (parameter of '${name}')`);
      if (p.initializer) fail(p, `default parameter values are not supported (parameter of '${name}')`);
      if (p.questionToken) fail(p, `optional parameters are not supported (parameter of '${name}')`);
      const t = annotationType(p.type, `parameter '${pName.text}' of '${name}'`, p);
      if (!t) return fail(p, `parameter '${pName.text}' of '${name}' needs an explicit ': number' or ': boolean' annotation in v1`);
      return { tsName: pName.text, leanName: leanIdent(pName.text), type: t };
    });
    const seen = new Set<string>();
    for (const p of params) {
      if (seen.has(p.tsName)) fail(fn.node, `duplicate parameter '${p.tsName}' in '${name}'`);
      seen.add(p.tsName);
    }
    sigs.set(name, {
      params,
      annotatedReturn: annotationType(fn.returnTypeNode, `return type of '${name}'`, fn.node),
    });
  }

  // ---- call graph: reject recursion, get callee-first order ----------------
  const calleesOf = (fn: FnLike): string[] => {
    const out: string[] = [];
    const walk = (n: ts.Node): void => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && fnLikes.has(n.expression.text)) {
        out.push(n.expression.text);
      }
      n.forEachChild(walk);
    };
    walk(fn.body);
    return out;
  };
  const order: string[] = [];
  const state = new Map<string, "visiting" | "done">();
  const visit = (name: string, path: string[]): void => {
    const s = state.get(name);
    if (s === "done") return;
    if (s === "visiting") {
      fail(fnLikes.get(name)!.node, `recursive call cycle (${[...path, name].join(" -> ")}) is not supported in v1`);
    }
    state.set(name, "visiting");
    for (const c of calleesOf(fnLikes.get(name)!)) visit(c, [...path, name]);
    state.set(name, "done");
    order.push(name);
  };
  for (const name of fnLikes.keys()) visit(name, []);

  // ---- expression translation ----------------------------------------------
  const transExpr = (expr: ts.Expression, env: Map<string, LeanType>): TypedExpr => {
    if (ts.isNumericLiteral(expr)) {
      const value = Number(expr.text);
      if (!Number.isInteger(value)) fail(expr, `non-integer literal '${expr.text}': TS float semantics are out of v1 scope (modelled numbers are mathematical integers)`);
      if (!Number.isSafeInteger(value)) fail(expr, `integer literal '${expr.text}' is too large to model exactly`);
      return { code: `${value}`, type: "Int" };
    }
    if (expr.kind === ts.SyntaxKind.TrueKeyword) return { code: "true", type: "Bool" };
    if (expr.kind === ts.SyntaxKind.FalseKeyword) return { code: "false", type: "Bool" };
    if (ts.isIdentifier(expr)) {
      const t = env.get(expr.text);
      if (t) return { code: leanIdent(expr.text), type: t };
      if (fnLikes.has(expr.text)) fail(expr, `function '${expr.text}' used as a value; closures / first-class functions are not supported in v1`);
      return fail(expr, `unknown identifier '${expr.text}'`);
    }
    if (ts.isParenthesizedExpression(expr)) return transExpr(expr.expression, env);
    if (ts.isAsExpression(expr) || ts.isTypeAssertionExpression(expr) || ts.isNonNullExpression(expr)) {
      return transExpr(expr.expression, env);
    }
    if (ts.isPrefixUnaryExpression(expr)) {
      const operand = transExpr(expr.operand, env);
      switch (expr.operator) {
        case ts.SyntaxKind.MinusToken:
          if (operand.type !== "Int") fail(expr, "unary '-' needs an Int operand");
          return { code: `(- ${operand.code})`, type: "Int" };
        case ts.SyntaxKind.PlusToken:
          if (operand.type !== "Int") fail(expr, "unary '+' needs an Int operand");
          return operand;
        case ts.SyntaxKind.ExclamationToken:
          if (operand.type !== "Bool") fail(expr, "'!' needs a Bool operand");
          return { code: `(!${operand.code})`, type: "Bool" };
        default:
          return fail(expr, `unsupported prefix operator '${ts.SyntaxKind[expr.operator]}'`);
      }
    }
    if (ts.isBinaryExpression(expr)) return transBinary(expr, env);
    if (ts.isConditionalExpression(expr)) {
      const cond = transExpr(expr.condition, env);
      if (cond.type !== "Bool") fail(expr.condition, "ternary condition must be Bool");
      const thenT = transExpr(expr.whenTrue, env);
      const elseT = transExpr(expr.whenFalse, env);
      if (thenT.type !== elseT.type) fail(expr, `ternary branches must have the same type (got ${thenT.type} and ${elseT.type})`);
      return { code: `(if ${cond.code} then ${thenT.code} else ${elseT.code})`, type: thenT.type };
    }
    if (ts.isCallExpression(expr)) {
      const calleeNode = asIdent(expr.expression, expr, "only direct calls to named sibling functions are supported (no method/property calls)");
      const callee = calleeNode.text;
      if (env.has(callee)) fail(expr, `'${callee}' is a local variable here; calling values is not supported in v1`);
      const sig = sigs.get(callee);
      if (!sig) return fail(expr, `call to unknown function '${callee}' (imports are not supported)`);
      const sigParams = sig.params;
      const sigReturn = sig.returnType;
      if (sigReturn === undefined) return fail(expr, `call to not-yet-translated function '${callee}'`);
      if (expr.arguments.length !== sigParams.length) {
        fail(expr, `call to '${callee}' has ${expr.arguments.length} argument(s), expected ${sigParams.length}`);
      }
      const args = expr.arguments.map((a, i) => {
        const t = transExpr(a, env);
        const expected = sigParams[i]!.type;
        if (t.type !== expected) fail(a, `argument ${i + 1} of '${callee}' must be ${expected}, got ${t.type}`);
        return t.code;
      });
      const head = `${prefix}${leanIdent(callee)}`;
      return { code: args.length ? `(${head} ${args.join(" ")})` : `${head}`, type: sigReturn };
    }
    return fail(expr, "unsupported expression in v1 subset");
  };

  const transBinary = (expr: ts.BinaryExpression, env: Map<string, LeanType>): TypedExpr => {
    const op = expr.operatorToken.kind;
    const splitOps: [ts.SyntaxKind, string][] = [
      [ts.SyntaxKind.SlashToken, "/"], [ts.SyntaxKind.PercentToken, "%"],
      [ts.SyntaxKind.AsteriskAsteriskToken, "**"],
    ];
    for (const [kind, text] of splitOps) {
      if (op === kind) fail(expr, `'${text}' is not in v1: JS division/remainder/exponent semantics vs Lean's differ on negatives and need dedicated lemmas (roadmap)`);
    }
    const l = transExpr(expr.left, env);
    const r = transExpr(expr.right, env);
    const needInt = (what: string): void => {
      if (l.type !== "Int" || r.type !== "Int") fail(expr, `${what} needs Int operands (got ${l.type} and ${r.type})`);
    };
    const needBool = (what: string): void => {
      if (l.type !== "Bool" || r.type !== "Bool") fail(expr, `${what} needs Bool operands (got ${l.type} and ${r.type})`);
    };
    switch (op) {
      case ts.SyntaxKind.PlusToken: needInt("'+'"); return { code: `(${l.code} + ${r.code})`, type: "Int" };
      case ts.SyntaxKind.MinusToken: needInt("'-'"); return { code: `(${l.code} - ${r.code})`, type: "Int" };
      case ts.SyntaxKind.AsteriskToken: needInt("'*'"); return { code: `(${l.code} * ${r.code})`, type: "Int" };
      case ts.SyntaxKind.LessThanToken: needInt("'<'"); return { code: `(decide (${l.code} < ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.LessThanEqualsToken: needInt("'<='"); return { code: `(decide (${l.code} ≤ ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.GreaterThanToken: needInt("'>'"); return { code: `(decide (${l.code} > ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.GreaterThanEqualsToken: needInt("'>='"); return { code: `(decide (${l.code} ≥ ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.EqualsEqualsToken:
      case ts.SyntaxKind.EqualsEqualsEqualsToken:
        if (l.type !== r.type) fail(expr, `equality operands must have the same type (got ${l.type} and ${r.type})`);
        return { code: `(decide (${l.code} = ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.ExclamationEqualsToken:
      case ts.SyntaxKind.ExclamationEqualsEqualsToken:
        if (l.type !== r.type) fail(expr, `equality operands must have the same type (got ${l.type} and ${r.type})`);
        return { code: `(decide (${l.code} ≠ ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.AmpersandAmpersandToken: needBool("'&&'"); return { code: `(${l.code} && ${r.code})`, type: "Bool" };
      case ts.SyntaxKind.BarBarToken: needBool("'||'"); return { code: `(${l.code} || ${r.code})`, type: "Bool" };
      default:
        return fail(expr, `unsupported binary operator '${expr.operatorToken.getText(sf)}'`);
    }
  };

  // ---- statement-list translation (statements -> one Lean expression) -----
  const branchStmts = (s: ts.Statement): ts.Statement[] => (ts.isBlock(s) ? [...s.statements] : [s]);

  const transStmts = (stmts: readonly ts.Statement[], envIn: Map<string, LeanType>): TypedExpr => {
    if (stmts.length === 0) fail(sf, "reached end of a function body without a return (v1 requires every path to return a value)");
    const [first, ...rest] = stmts as [ts.Statement, ...ts.Statement[]];
    if (ts.isReturnStatement(first)) {
      const retExpr = first.expression;
      if (!retExpr) return fail(first, "bare 'return;' is not supported (v1 functions return Int or Bool)");
      return transExpr(retExpr, envIn);
    }
    if (ts.isVariableStatement(first)) {
      const decls = first.declarationList.declarations;
      const go = (i: number, env: Map<string, LeanType>): TypedExpr => {
        if (i >= decls.length) return transStmts(rest, env);
        const decl = decls[i]!;
        const declName = asIdent(decl.name, decl, "destructuring declarations are not supported");
        const declInit = decl.initializer;
        if (!declInit) return fail(decl, `'${declName.text}' needs an initializer in v1`);
        const init = transExpr(declInit, env);
        const annotated = annotationType(decl.type, `variable '${declName.text}'`, decl);
        if (annotated && annotated !== init.type) fail(decl, `variable '${declName.text}' is annotated ${annotated} but its initializer is ${init.type}`);
        const env2 = new Map(env);
        env2.set(declName.text, init.type);
        const inner = go(i + 1, env2);
        return { code: `(let ${leanIdent(declName.text)} : ${init.type} := ${init.code}; ${inner.code})`, type: inner.type };
      };
      return go(0, envIn);
    }
    if (ts.isIfStatement(first)) {
      const cond = transExpr(first.expression, envIn);
      if (cond.type !== "Bool") fail(first.expression, "'if' condition must be Bool");
      const thenT = transStmts([...branchStmts(first.thenStatement), ...rest], new Map(envIn));
      const elseT = first.elseStatement
        ? transStmts([...branchStmts(first.elseStatement), ...rest], new Map(envIn))
        : transStmts(rest, new Map(envIn));
      if (thenT.type !== elseT.type) fail(first, `'if' branches must have the same type (got ${thenT.type} and ${elseT.type})`);
      return { code: `(if ${cond.code} then ${thenT.code} else ${elseT.code})`, type: thenT.type };
    }
    if (ts.isBlock(first)) return transStmts([...first.statements, ...rest], envIn);
    return fail(first, "unsupported statement in v1 subset (only const/let declarations, return, if/else and blocks)");
  };

  // ---- translate functions in callee-first order ---------------------------
  const functions: FnMeta[] = [];
  const defs: string[] = [];
  for (const name of order) {
    const fn = fnLikes.get(name)!;
    const sig = sigs.get(name)!;
    const env = new Map<string, LeanType>(sig.params.map((p) => [p.tsName, p.type]));
    const body = ts.isBlock(fn.body) ? transStmts(fn.body.statements, env) : transExpr(fn.body, env);
    if (sig.annotatedReturn && sig.annotatedReturn !== body.type) {
      fail(fn.node, `'${name}' is annotated to return ${sig.annotatedReturn} but its body returns ${body.type}`);
    }
    sig.returnType = sig.annotatedReturn ?? body.type;
    const leanName = `${prefix}${leanIdent(name)}`;
    const paramsCode = sig.params.map((p) => `(${p.leanName} : ${p.type})`).join(" ");
    defs.push(paramsCode ? `def ${leanName} ${paramsCode} : ${sig.returnType} := ${body.code}` : `def ${leanName} : ${sig.returnType} := ${body.code}`);
    functions.push({ tsName: name, leanName, params: sig.params, returnType: sig.returnType });
  }

  return {
    prefix,
    functions,
    entry: functions.find((f) => f.tsName === entryName)!,
    defsCode: defs.join("\n\n"),
  };
}

export function listTopLevelFunctions(sourceText: string, fileName: string): string[] {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const names: string[] = [];
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) names.push(stmt.name.text);
    else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name)) names.push(decl.name.text);
      }
    }
  }
  return names;
}

function register(
  map: Map<string, FnLike>,
  name: string,
  params: readonly ts.ParameterDeclaration[],
  body: ts.Block | ts.Expression,
  returnTypeNode: ts.TypeNode | undefined,
  node: ts.Node,
  fail: (node: ts.Node, msg: string) => never,
): void {
  if (map.has(name)) fail(node, `duplicate function '${name}'`);
  map.set(name, { name, params, body, returnTypeNode, node });
}
