// TS-subset -> Lean translator.
//
// Deliberately small and strict: anything outside the documented v1 subset
// is a TranslateError, never a silent mistranslation.
//
// Subset (see README for the full table):
//   - top-level function declarations / const arrow functions; imports of
//     installed libraries are allowed — reproof infers imported functions'
//     semantics by executing the real library code (see inferlib.ts) and
//     rejects loudly whatever it cannot infer and verify
//   - params and returns annotated `number` (-> Lean Int), `boolean`
//     (-> Bool), `string` (-> String), or tuple types like [number, string]
//     (-> Lean Prod)
//   - bodies: const/let declarations with initializers, return, if/else, blocks
//   - expressions: integer/string literals, true/false, identifiers,
//     + - * ! unary -, comparisons, equality, && ||, ternary, calls to
//     sibling functions, calls to imported library functions (semantics
//     inferred by execution, see above), tuple/list literals and tuple
//     indexing, template literals, .toString() / .padStart() / .map() /
//     .filter() / .find() / .slice(), .length on strings/lists, and sibling
//     functions passed as values
//   - no mutation, closures/lambdas as values, recursion, floats, /, %,
//     general arrays/objects as variables
import { dirname, resolve } from "node:path";
import ts from "typescript";
import { InferError, inferLibraryFunction, type Term } from "./inferlib.js";
import {
  flattenProd,
  funType,
  funTypeOfSig,
  isFunType,
  isListType,
  isProdType,
  leanTypeCode,
  listType,
  prodType,
  sameLeanType,
  type FunLeanType,
  type LeanType,
} from "./types.js";

export { leanTypeCode, sameLeanType, type LeanType } from "./types.js";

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
  /** Lean names of top-level literal tables (consts), in declaration order. */
  consts: string[];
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
  // Named imports from installed libraries. Their semantics are never
  // hardcoded here: at each use site the translator infers a definition by
  // executing the real library code (inferlib.ts) and fails loudly if that
  // is impossible. Default/namespace/aliased imports are not supported.
  const imports = new Map<string, string>(); // local name -> module specifier
  // Top-level literal tables (const data), emitted before the functions.
  const globals = new Map<string, { type: LeanType }>();
  const globalDecls: { name: string; init: ts.Expression; typeNode: ts.TypeNode | undefined; node: ts.Node }[] = [];
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "";
      if (!spec) fail(stmt, "import specifier must be a string literal");
      const clause = stmt.importClause;
      if (!clause || clause.isTypeOnly) {
        fail(stmt, "only named value imports are supported (e.g. import { pipe } from \"some-library\")");
      }
      const bindings = (clause as ts.ImportClause).namedBindings;
      if (!bindings || !ts.isNamedImports(bindings)) {
        fail(stmt, "only named value imports are supported (e.g. import { pipe } from \"some-library\")");
      }
      for (const el of (bindings as ts.NamedImports).elements) {
        if (el.propertyName) fail(el, "aliased imports are not supported; import under the exported name");
        const prev = imports.get(el.name.text);
        if (prev !== undefined && prev !== spec) fail(el, `'${el.name.text}' is imported from both '${prev}' and '${spec}'`);
        imports.set(el.name.text, spec);
      }
    } else if (ts.isFunctionDeclaration(stmt)) {
      const fname = stmt.name;
      if (!fname) return fail(stmt, "anonymous functions are not supported");
      const fbody = stmt.body;
      if (!fbody) return fail(stmt, "function without a body");
      register(fnLikes, fname.text, stmt.parameters, fbody, stmt.type, stmt, fail);
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        const dname = asIdent(decl.name, decl, "destructuring declarations are not supported");
        const init = decl.initializer;
        if (!init) return fail(decl, "top-level variables need an initializer (a function or a literal table)");
        if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) {
          globalDecls.push({ name: dname.text, init, typeNode: decl.type, node: decl });
          continue;
        }
        register(fnLikes, dname.text, init.parameters, init.body, init.type, decl, fail);
      }
    } else if (stmt.kind !== ts.SyntaxKind.EmptyStatement) {
      fail(stmt, "unsupported top-level statement; reproof files contain only function declarations, literal const tables, and imports");
    }
  }
  for (const b of imports.keys()) {
    if (fnLikes.has(b)) fail(fnLikes.get(b)!.node, `'${b}' is both an imported library function and a locally defined function`);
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
    if (node.kind === ts.SyntaxKind.StringKeyword) return "String";
    if (ts.isTupleTypeNode(node)) {
      if (node.elements.length < 2) return fail(at, `${what} tuple type needs at least 2 elements (got ${node.getText(sf)})`);
      const elTypes = node.elements.map((el, i) => {
        const t = annotationType(el, `${what} tuple element ${i + 1}`, at);
        if (t === undefined) return fail(at, `${what} tuple element ${i + 1} needs a type`);
        return t;
      });
      let t = elTypes[elTypes.length - 1]!;
      for (let i = elTypes.length - 2; i >= 0; i--) t = prodType(elTypes[i]!, t);
      return t;
    }
    if (ts.isFunctionTypeNode(node)) {
      const paramTypes = node.parameters.map((p) => {
        const t = annotationType(p.type, `${what} function-type parameter`, at);
        if (t === undefined) return fail(at, `${what} function-type parameters need types like '(timestamp: number) => number'`);
        return t;
      });
      const ret = annotationType(node.type, `${what} function-type return`, at);
      if (ret === undefined) return fail(at, `${what} function type needs a return type`);
      return funTypeOfSig(paramTypes, ret);
    }
    if (ts.isArrayTypeNode(node)) {
      const el = annotationType(node.elementType, `${what} array element`, at);
      if (el === undefined) return fail(at, `${what} array element needs a type`);
      return listType(el);
    }
    if (ts.isTypeReferenceNode(node) && node.typeName.getText(sf) === "Array" && node.typeArguments?.length === 1) {
      const el = annotationType(node.typeArguments[0], `${what} array element`, at);
      if (el === undefined) return fail(at, `${what} array element needs a type`);
      return listType(el);
    }
    return fail(at, `${what} must be annotated ': number', ': boolean', ': string', a tuple type like '[number, string]', or an array type like 'string[]' (got ${node.getText(sf)})`);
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
      if (!t) return fail(p, `parameter '${pName.text}' of '${name}' needs an explicit ': number', ': boolean', ': string', or tuple annotation`);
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
    // Names bound inside the body (params, locals) shadow sibling functions:
    // a parameter renamed to match the function name is not a self-call.
    const bound = new Set<string>();
    for (const p of fn.params) if (ts.isIdentifier(p.name)) bound.add(p.name.text);
    const collectBound = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) bound.add(n.name.text);
      n.forEachChild(collectBound);
    };
    collectBound(fn.body);
    const out: string[] = [];
    const walk = (n: ts.Node): void => {
      // Any reference to a sibling function (direct call or passed as a
      // value to an imported library function like juxt/pipe) is a dependency. Property names
      // (`d.hour`) and shadowed locals are not references.
      if (
        ts.isIdentifier(n) && fnLikes.has(n.text) && !bound.has(n.text) &&
        !(n.parent && ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)
      ) {
        out.push(n.text);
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
  // Imported library functions: semantics are inferred by executing the
  // real installed library (inferlib.ts) — never hardcoded per dependency.
  // The inferred term is converted to Lean here and type-checked against
  // the actual argument types at this use site.
  let libCounter = 0;
  const freshVar = (base: string, env: Map<string, LeanType>): string => {
    for (;;) {
      const cand = `${base}${++libCounter}`;
      if (!env.has(cand) && !fnLikes.has(cand) && !imports.has(cand)) return cand;
    }
  };

  // Out-of-bounds / not-found default for a value type (the subset's analogue
  // of JS `undefined`): componentwise defaults for tuples and lists. Function
  // types have no default and fail loudly at the use site.
  const defaultCode = (t: LeanType): string | undefined => {
    if (t === "Int") return "0";
    if (t === "Bool") return "false";
    if (t === "String") return `""`;
    if (isProdType(t)) {
      const a = defaultCode(t.fst);
      const b = defaultCode(t.snd);
      return a !== undefined && b !== undefined ? `(${a}, ${b})` : undefined;
    }
    if (isListType(t)) return "[]";
    return undefined;
  };

  interface TermCtx {
    argCodes: string[];
    argTypes: LeanType[];
    inputVar?: string;
    inputType?: LeanType;
  }

  const typeAtPath = (base: LeanType, path: number[], at: ts.Node, what: string): LeanType => {
    let t = base;
    for (const idx of path) {
      if (!isProdType(t)) return fail(at, `${what} projects component ${idx} of non-tuple type ${leanTypeCode(t)} in inferred definition`);
      if (idx === 0) t = t.fst;
      else if (idx === 1) t = t.snd;
      else return fail(at, `${what} projects out-of-range component ${idx} in inferred definition`);
    }
    return t;
  };

  const projectionCode = (base: string, path: number[]): string => {
    let code = base;
    for (const idx of path) code = idx === 0 ? `(${code}.1)` : `(${code}.2)`;
    return code;
  };

  const convertTerm = (term: Term, ctx: TermCtx, expected: LeanType | undefined, at: ts.Node): TypedExpr => {
    switch (term.k) {
      case "input": {
        if (!ctx.inputVar || !ctx.inputType) return fail(at, "inferred definition references an input outside a curried definition");
        return { code: projectionCode(ctx.inputVar, term.path), type: typeAtPath(ctx.inputType, term.path, at, "inferred input") };
      }
      case "data": {
        const base = ctx.argTypes[term.i];
        if (base === undefined) return fail(at, "inferred definition references a missing argument");
        return { code: projectionCode(ctx.argCodes[term.i]!, term.path), type: typeAtPath(base, term.path, at, "inferred argument") };
      }
      case "argFn": {
        const t = ctx.argTypes[term.i];
        if (t === undefined) return fail(at, "inferred definition references a missing argument");
        return { code: ctx.argCodes[term.i]!, type: t };
      }
      case "lit": {
        if (typeof term.v === "string") return { code: JSON.stringify(term.v), type: "String" };
        if (typeof term.v === "boolean") return { code: term.v ? "true" : "false", type: "Bool" };
        if (!Number.isInteger(term.v) || !Number.isSafeInteger(term.v)) return fail(at, `inferred literal ${term.v} is not an integer`);
        return { code: `${term.v}`, type: "Int" };
      }
      case "call": {
        const fc = convertTerm(term.fn, ctx, undefined, at);
        if (!isFunType(fc.type)) return fail(at, `inferred definition calls a non-function value of type ${leanTypeCode(fc.type)}`);
        const ac = convertTerm(term.arg, ctx, fc.type.dom, at);
        if (!sameLeanType(ac.type, fc.type.dom)) return fail(at, `inferred call argument has type ${leanTypeCode(ac.type)}, expected ${leanTypeCode(fc.type.dom)}`);
        return { code: `(${fc.code} ${ac.code})`, type: fc.type.cod };
      }
      case "concat": {
        const parts = term.parts.map((p) => {
          const c = convertTerm(p, ctx, "String", at);
          if (c.type === "String") return c.code;
          if (c.type === "Int" || c.type === "Bool") return `(toString ${c.code})`;
          return fail(at, `inferred string concatenation contains ${leanTypeCode(c.type)}`);
        });
        if (parts.length === 0) return { code: `""`, type: "String" };
        return { code: parts.reduce((acc, x) => `(${acc} ++ ${x})`), type: "String" };
      }
      case "array": {
        if (expected && isListType(expected)) {
          const elems = term.elems.map((e) => {
            const c = convertTerm(e, ctx, expected.elem, at);
            if (!sameLeanType(c.type, expected.elem)) return fail(at, `inferred array element has type ${leanTypeCode(c.type)}, expected ${leanTypeCode(expected.elem)}`);
            return c.code;
          });
          return { code: `[${elems.join(", ")}]`, type: expected };
        }
        if (expected && isProdType(expected)) {
          const comps = flattenProd(expected)!;
          if (term.elems.length !== comps.length) return fail(at, `inferred tuple has ${term.elems.length} components, expected ${comps.length}`);
          const elems = term.elems.map((e, i) => {
            const c = convertTerm(e, ctx, comps[i], at);
            if (!sameLeanType(c.type, comps[i]!)) return fail(at, `inferred tuple component ${i + 1} has type ${leanTypeCode(c.type)}, expected ${leanTypeCode(comps[i]!)}`);
            return c.code;
          });
          let code = elems[elems.length - 1]!;
          for (let i = elems.length - 2; i >= 0; i--) code = `(${elems[i]}, ${code})`;
          return { code, type: expected };
        }
        const elems = term.elems.map((e) => convertTerm(e, ctx, undefined, at));
        if (elems.length === 0) return fail(at, "inferred empty array has ambiguous type");
        if (elems.every((e) => sameLeanType(e.type, elems[0]!.type))) {
          return { code: `[${elems.map((e) => e.code).join(", ")}]`, type: listType(elems[0]!.type) };
        }
        let t: LeanType = elems[elems.length - 1]!.type;
        let code = elems[elems.length - 1]!.code;
        for (let i = elems.length - 2; i >= 0; i--) {
          code = `(${elems[i]!.code}, ${code})`;
          t = prodType(elems[i]!.type, t);
        }
        return { code, type: t };
      }
      case "intercalate": {
        if (!ctx.inputVar || !ctx.inputType || !isListType(ctx.inputType) || ctx.inputType.elem !== "String") {
          return fail(at, "inferred intercalate definition received a non-string-list input");
        }
        if (ctx.argTypes[term.sepIndex] !== "String") return fail(at, "inferred intercalate separator is not a string argument");
        let code = `(tsIntercalate ${ctx.argCodes[term.sepIndex]!} ${ctx.inputVar})`;
        if (term.prefix) code = `(${JSON.stringify(term.prefix)} ++ ${code})`;
        if (term.suffix) code = `(${code} ++ ${JSON.stringify(term.suffix)})`;
        return { code, type: "String" };
      }
    }
  };

  const transLibraryCall = (name: string, spec: string, expr: ts.CallExpression, env: Map<string, LeanType>): TypedExpr => {
    const argTs = expr.arguments.map((a) => transExpr(a, env));
    let def: ReturnType<typeof inferLibraryFunction>;
    try {
      def = inferLibraryFunction(spec, name, argTs.map((t) => t.type), dirname(resolve(fileName)));
    } catch (e) {
      if (e instanceof InferError) return fail(expr, e.message);
      throw e;
    }
    const ctx: TermCtx = { argCodes: argTs.map((t) => t.code), argTypes: argTs.map((t) => t.type) };
    if (def.kind === "direct") return convertTerm(def.term, ctx, undefined, expr);
    const inputType = def.inputType!;
    const v = freshVar("libArg", env);
    const body = convertTerm(def.term, { ...ctx, inputVar: v, inputType }, undefined, expr);
    return { code: `(fun (${v} : ${leanTypeCode(inputType)}) => ${body.code})`, type: funType(inputType, body.type) };
  };

  const transLambda = (
    node: ts.ArrowFunction | ts.FunctionExpression,
    env: Map<string, LeanType>,
    overrides?: Map<string, LeanType>,
  ): TypedExpr => {
    if (ts.isFunctionExpression(node) && node.name) fail(node, "named function expressions are not supported");
    if (node.parameters.length === 0) fail(node, "lambdas need at least 1 parameter");
    const paramTypes: LeanType[] = [];
    const env2 = new Map(env);
    const binders: string[] = [];
    const seen = new Set<string>();
    for (const p of node.parameters) {
      const pName = asIdent(p.name, p, "lambda parameter must be a plain identifier");
      if (seen.has(pName.text)) fail(p, `duplicate lambda parameter '${pName.text}'`);
      seen.add(pName.text);
      if (p.dotDotDotToken) fail(p, "rest parameters are not supported in lambdas");
      if (p.initializer) fail(p, "default parameter values are not supported in lambdas");
      if (p.questionToken) fail(p, "optional parameters are not supported in lambdas");
      const annotated = annotationType(p.type, `lambda parameter '${pName.text}'`, p);
      const locked = overrides?.get(pName.text);
      const t = locked ?? annotated;
      if (!t) return fail(p, `lambda parameter '${pName.text}' needs a type annotation (only .map callbacks get an inferred parameter type)`);
      if (locked && annotated && !sameLeanType(locked, annotated)) fail(p, `lambda parameter '${pName.text}' is annotated ${leanTypeCode(annotated)} but the context expects ${leanTypeCode(locked)}`);
      paramTypes.push(t);
      env2.set(pName.text, t);
      binders.push(`(${leanIdent(pName.text)} : ${leanTypeCode(t)})`);
    }
    const body = ts.isBlock(node.body) ? transStmts(node.body.statements, env2) : transExpr(node.body, env2);
    return { code: `(fun ${binders.join(" ")} => ${body.code})`, type: funTypeOfSig(paramTypes, body.type) };
  };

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
      const g = globals.get(expr.text);
      if (g) return { code: `${prefix}${leanIdent(expr.text)}`, type: g.type };
      const sig = sigs.get(expr.text);
      if (sig && fnLikes.has(expr.text)) {
        if (sig.returnType === undefined) return fail(expr, `function '${expr.text}' used as a value before it is translated`);
        return {
          code: `${prefix}${leanIdent(expr.text)}`,
          type: funTypeOfSig(sig.params.map((p) => p.type), sig.returnType),
        };
      }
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
      if (!sameLeanType(thenT.type, elseT.type)) fail(expr, `ternary branches must have the same type (got ${leanTypeCode(thenT.type)} and ${leanTypeCode(elseT.type)})`);
      return { code: `(if ${cond.code} then ${thenT.code} else ${elseT.code})`, type: thenT.type };
    }
    if (ts.isCallExpression(expr)) {
      // Method calls: x.toString(), s.padStart(len[, fill])
      if (ts.isPropertyAccessExpression(expr.expression)) {
        const prop = expr.expression.name.text;
        const objNode = expr.expression.expression;
        if (prop === "toString") {
          if (expr.arguments.length !== 0) fail(expr, "toString() takes no arguments");
          const obj = transExpr(objNode, env);
          if (obj.type === "String") return obj;
          if (obj.type === "Int" || obj.type === "Bool") return { code: `(toString ${obj.code})`, type: "String" };
          return fail(expr, `toString() is supported on number/boolean/string, got ${leanTypeCode(obj.type)}`);
        }
        if (prop === "padStart") {
          if (expr.arguments.length < 1 || expr.arguments.length > 2) fail(expr, `padStart takes 1 or 2 arguments (targetLength[, padString]), got ${expr.arguments.length}`);
          const obj = transExpr(objNode, env);
          if (obj.type !== "String") fail(objNode, `padStart needs a string receiver (got ${leanTypeCode(obj.type)})`);
          const len = transExpr(expr.arguments[0]!, env);
          if (len.type !== "Int") fail(expr.arguments[0]!, `padStart targetLength must be a number (got ${leanTypeCode(len.type)})`);
          let fillCode = `" "`;
          if (expr.arguments.length === 2) {
            const fill = transExpr(expr.arguments[1]!, env);
            if (fill.type !== "String") fail(expr.arguments[1]!, `padStart padString must be a string (got ${leanTypeCode(fill.type)})`);
            fillCode = fill.code;
          }
          return { code: `(tsPadStart ${obj.code} ${len.code} ${fillCode})`, type: "String" };
        }
        if (prop === "map") {
          if (expr.arguments.length !== 1) fail(expr, `map takes exactly 1 argument (the callback), got ${expr.arguments.length}`);
          const recv = transExpr(objNode, env);
          if (!isListType(recv.type)) return fail(objNode, `.map needs a list receiver (got ${leanTypeCode(recv.type)})`);
          const elem = recv.type.elem;
          const cbNode = expr.arguments[0]!;
          let cbCode: string;
          let cbCod: LeanType;
          if (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) {
            if (cbNode.parameters.length > 1) fail(cbNode, ".map callbacks with more than 1 parameter are not supported");
            if (cbNode.parameters.length === 0) {
              const body = ts.isBlock(cbNode.body) ? transStmts(cbNode.body.statements, env) : transExpr(cbNode.body, env);
              const v = freshVar("mapElem", env);
              cbCode = `(fun (${v} : ${leanTypeCode(elem)}) => ${body.code})`;
              cbCod = body.type;
            } else {
              const p0 = cbNode.parameters[0]!;
              const pName = asIdent(p0.name, p0, ".map callback parameter must be a plain identifier");
              const cb = transLambda(cbNode, env, new Map([[pName.text, elem]]));
              cbCode = cb.code;
              cbCod = (cb.type as FunLeanType).cod;
            }
          } else {
            const cb = transExpr(cbNode, env);
            if (!isFunType(cb.type)) return fail(cbNode, `.map callback must be a function (got ${leanTypeCode(cb.type)})`);
            if (!sameLeanType(cb.type.dom, elem)) return fail(cbNode, `.map callback must accept ${leanTypeCode(elem)} (got ${leanTypeCode(cb.type.dom)})`);
            cbCode = cb.code;
            cbCod = cb.type.cod;
          }
          return { code: `(List.map ${cbCode} ${recv.code})`, type: listType(cbCod) };
        }
        if (prop === "filter" || prop === "find") {
          if (expr.arguments.length !== 1) fail(expr, `${prop}() takes exactly 1 argument (the predicate)`);
          const recv = transExpr(objNode, env);
          if (!isListType(recv.type)) return fail(objNode, `.${prop} needs a list receiver (got ${leanTypeCode(recv.type)})`);
          const elem = recv.type.elem;
          const cbNode = expr.arguments[0]!;
          let cbCode: string;
          let cbCod: LeanType;
          if (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) {
            if (cbNode.parameters.length > 1) fail(cbNode, `.${prop}() callbacks with more than 1 parameter are not supported`);
            if (cbNode.parameters.length === 0) {
              const body = ts.isBlock(cbNode.body) ? transStmts(cbNode.body.statements, env) : transExpr(cbNode.body, env);
              const v = freshVar("predElem", env);
              cbCode = `(fun (${v} : ${leanTypeCode(elem)}) => ${body.code})`;
              cbCod = body.type;
            } else {
              const p0 = cbNode.parameters[0]!;
              const pName = asIdent(p0.name, p0, `.${prop}() callback parameter must be a plain identifier`);
              const cb = transLambda(cbNode, env, new Map([[pName.text, elem]]));
              cbCode = cb.code;
              cbCod = (cb.type as FunLeanType).cod;
            }
          } else {
            const cb = transExpr(cbNode, env);
            if (!isFunType(cb.type)) return fail(cbNode, `.${prop}() predicate must be a function (got ${leanTypeCode(cb.type)})`);
            if (!sameLeanType(cb.type.dom, elem)) return fail(cbNode, `.${prop}() predicate must accept ${leanTypeCode(elem)} (got ${leanTypeCode(cb.type.dom)})`);
            cbCode = cb.code;
            cbCod = cb.type.cod;
          }
          if (cbCod !== "Bool") return fail(expr.arguments[0]!, `.${prop}() predicate must return boolean (got ${leanTypeCode(cbCod)}); JS truthiness is not modelled`);
          if (prop === "filter") {
            return { code: `(List.filter ${cbCode} ${recv.code})`, type: recv.type };
          }
          const dflt = defaultCode(elem);
          if (dflt === undefined) return fail(expr, `.find() over elements of type ${leanTypeCode(elem)} is not supported (no not-found default; JS gives undefined)`);
          return { code: `(tsListFindD ${cbCode} ${recv.code} ${dflt})`, type: elem };
        }
        if (prop === "slice") {
          if (expr.arguments.length < 1 || expr.arguments.length > 2) fail(expr, `slice takes 1 or 2 arguments (start[, stop]), got ${expr.arguments.length}`);
          const recv = transExpr(objNode, env);
          const start = transExpr(expr.arguments[0]!, env);
          if (start.type !== "Int") fail(expr.arguments[0]!, `slice start must be a number (got ${leanTypeCode(start.type)})`);
          let endCode: string;
          if (expr.arguments.length === 2) {
            const stop = transExpr(expr.arguments[1]!, env);
            if (stop.type !== "Int") fail(expr.arguments[1]!, `slice stop must be a number (got ${leanTypeCode(stop.type)})`);
            endCode = stop.code;
          } else {
            endCode = `(${recv.code}.length : Int)`;
          }
          if (recv.type === "String") return { code: `(tsSlice ${recv.code} ${start.code} ${endCode})`, type: "String" };
          if (isListType(recv.type)) return { code: `(tsListSlice ${recv.code} ${start.code} ${endCode})`, type: recv.type };
          return fail(objNode, `slice needs a string or list receiver (got ${leanTypeCode(recv.type)})`);
        }
        return fail(expr, `method '.${prop}()' is not supported in the subset (supported: toString(), padStart(), map(), filter(), find(), slice())`);
      }
      const calleeName = ts.isIdentifier(expr.expression) ? expr.expression.text : undefined;
      // Imported library functions (not shadowed locally): infer their
      // semantics by executing the real library (see inferlib.ts).
      if (calleeName && imports.has(calleeName) && !env.has(calleeName) && !fnLikes.has(calleeName)) {
        return transLibraryCall(calleeName, imports.get(calleeName)!, expr, env);
      }
      // General application: direct call to a sibling function, application
      // of a library result (pipe(...)(x), join(":")(p)), or of a local
      // function value. Function types are consumed one layer per argument;
      // leftover layers mean a partial application.
      const calleeT = transExpr(expr.expression, env);
      let curType: LeanType = calleeT.type;
      const argCodes: string[] = [];
      for (const [i, a] of expr.arguments.entries()) {
        if (!isFunType(curType)) {
          return fail(expr, calleeName
            ? `call to '${calleeName}' has too many arguments (argument ${i + 1} has no parameter to bind to)`
            : `too many arguments in call (argument ${i + 1} has no parameter to bind to)`);
        }
        const at = transExpr(a, env);
        if (!sameLeanType(at.type, curType.dom)) {
          return fail(a, calleeName
            ? `argument ${i + 1} of '${calleeName}' must be ${leanTypeCode(curType.dom)}, got ${leanTypeCode(at.type)}`
            : `call argument ${i + 1} must be ${leanTypeCode(curType.dom)}, got ${leanTypeCode(at.type)}`);
        }
        argCodes.push(at.code);
        curType = curType.cod;
      }
      return { code: argCodes.length ? `(${calleeT.code} ${argCodes.join(" ")})` : calleeT.code, type: curType };
    }
    if (ts.isStringLiteral(expr)) return { code: JSON.stringify(expr.text), type: "String" };
    if (ts.isNoSubstitutionTemplateLiteral(expr)) return { code: JSON.stringify(expr.text), type: "String" };
    if (ts.isTemplateExpression(expr)) {
      const terms: string[] = [];
      if (expr.head.text) terms.push(JSON.stringify(expr.head.text));
      for (const span of expr.templateSpans) {
        const e = transExpr(span.expression, env);
        if (e.type === "String") terms.push(e.code);
        else if (e.type === "Int" || e.type === "Bool") terms.push(`(toString ${e.code})`);
        else return fail(span.expression, `template interpolation must be number/boolean/string (got ${leanTypeCode(e.type)})`);
        if (span.literal.text) terms.push(JSON.stringify(span.literal.text));
      }
      if (terms.length === 0) return { code: `""`, type: "String" };
      return { code: terms.reduce((acc, t) => `(${acc} ++ ${t})`), type: "String" };
    }
    if (ts.isObjectLiteralExpression(expr)) {
      if (expr.properties.length === 0) return fail(expr, "empty object literals are not supported");
      const entries: { keyCode: string; value: TypedExpr }[] = [];
      let keyType: "Int" | "String" | undefined;
      let valType: LeanType | undefined;
      for (const prop of expr.properties) {
        if (!ts.isPropertyAssignment(prop)) return fail(prop, "object literals need plain 'key: value' properties (no shorthand/methods/spread)");
        const nameNode = prop.name;
        let keyCode: string;
        let kt: "Int" | "String";
        if (ts.isNumericLiteral(nameNode)) {
          const kv = Number(nameNode.text);
          if (!Number.isInteger(kv)) return fail(nameNode, "object numeric keys must be integers");
          kt = "Int";
          keyCode = `${kv}`;
        } else if (ts.isStringLiteral(nameNode)) {
          kt = "String";
          keyCode = JSON.stringify(nameNode.text);
        } else {
          return fail(nameNode, "object keys must be numeric or string literals");
        }
        if (keyType === undefined) keyType = kt;
        else if (keyType !== kt) return fail(prop, "object keys must be all numeric or all strings");
        const v = transExpr(prop.initializer, env);
        if (valType === undefined) valType = v.type;
        else if (!sameLeanType(valType, v.type)) return fail(prop, "object literal values must all have the same type");
        entries.push({ keyCode, value: v });
      }
      const vt = valType!;
      const dflt = defaultCode(vt);
      if (dflt === undefined) return fail(expr, `object literal values of type ${leanTypeCode(vt)} are not supported (no out-of-bounds default)`);
      const kvName = freshVar("objKey", env);
      let code = dflt;
      for (let i = entries.length - 1; i >= 0; i--) {
        code = `(if (decide (${kvName} = ${entries[i]!.keyCode})) then ${entries[i]!.value.code} else ${code})`;
      }
      return { code: `(fun (${kvName} : ${keyType}) => ${code})`, type: funType(keyType!, vt) };
    }
    if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) return transLambda(expr, env);
    if (ts.isArrayLiteralExpression(expr)) {
      if (expr.elements.length === 0) return fail(expr, "empty array literals are not supported (the element type cannot be inferred)");
      const els = expr.elements.map((el) => transExpr(el, env));
      if (els.every((e) => sameLeanType(e.type, els[0]!.type))) {
        return { code: `[${els.map((e) => e.code).join(", ")}]`, type: listType(els[0]!.type) };
      }
      let t: LeanType = els[els.length - 1]!.type;
      let code = els[els.length - 1]!.code;
      for (let i = els.length - 2; i >= 0; i--) {
        code = `(${els[i]!.code}, ${code})`;
        t = prodType(els[i]!.type, t);
      }
      return { code, type: t };
    }
    if (ts.isElementAccessExpression(expr)) {
      const obj = transExpr(expr.expression, env);
      if (isProdType(obj.type)) {
        if (!ts.isNumericLiteral(expr.argumentExpression)) return fail(expr, "tuple indexing needs a numeric literal index like d[0]");
        const idx = Number(expr.argumentExpression.text);
        if (!Number.isInteger(idx) || idx < 0) return fail(expr, `tuple index must be a non-negative integer (got ${expr.argumentExpression.getText(sf)})`);
        const proj = (code: string, ty: LeanType, i: number, depth: number): TypedExpr | undefined => {
          if (i === 0) {
            if (typeof ty !== "string" && ty.kind === "prod") return { code: `(${code}.1)`, type: ty.fst };
            // The final component itself, reached via .2 steps: (A × B) index 1 is B.
            return depth > 0 ? { code, type: ty } : undefined;
          }
          if (typeof ty === "string" || ty.kind !== "prod") return undefined;
          return proj(`(${code}.2)`, ty.snd, i - 1, depth + 1);
        };
        const r = proj(obj.code, obj.type, idx, 0);
        if (!r) return fail(expr, `index ${idx} is out of range for tuple type ${leanTypeCode(obj.type)}`);
        return r;
      }
      if (isListType(obj.type)) {
        const idxT = transExpr(expr.argumentExpression, env);
        if (idxT.type !== "Int") return fail(expr.argumentExpression, `list index must be a number (got ${leanTypeCode(idxT.type)})`);
        const elem = obj.type.elem;
        const dflt = defaultCode(elem);
        if (dflt === undefined) return fail(expr, `indexing a list of ${leanTypeCode(elem)} is not supported (no out-of-bounds default; JS gives undefined)`);
        return {
          code: `(tsListGetD ${obj.code} ${idxT.code} ${dflt})`,
          type: elem,
        };
      }
      if (isFunType(obj.type)) {
        // Indexing a finite-map object literal (modelled as a function).
        const idxT = transExpr(expr.argumentExpression, env);
        if (!sameLeanType(idxT.type, obj.type.dom)) return fail(expr.argumentExpression, `index must be ${leanTypeCode(obj.type.dom)} for this object type (got ${leanTypeCode(idxT.type)})`);
        return { code: `(${obj.code} ${idxT.code})`, type: obj.type.cod };
      }
      return fail(expr, `indexing a value of type ${leanTypeCode(obj.type)} is not supported`);
    }
    if (ts.isPropertyAccessExpression(expr)) {
      if (expr.name.text === "length") {
        const recv = transExpr(expr.expression, env);
        if (recv.type === "String" || isListType(recv.type)) {
          return { code: `(${recv.code}.length : Int)`, type: "Int" };
        }
        return fail(expr, `.length is supported on strings and lists (got ${leanTypeCode(recv.type)})`);
      }
      return fail(expr, "property access is not supported; model objects as tuples and use index access like d[0] (.length on strings/lists is supported)");
    }
    return fail(expr, "unsupported expression in v1 subset");
  };

  const literalIntValue = (node: ts.Expression): number | undefined => {
    if (ts.isNumericLiteral(node)) {
      const v = Number(node.text);
      return Number.isInteger(v) ? v : undefined;
    }
    if (ts.isParenthesizedExpression(node)) return literalIntValue(node.expression);
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken) {
      const v = literalIntValue(node.operand);
      return v === undefined ? undefined : -v;
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.PlusToken) return literalIntValue(node.operand);
    return undefined;
  };

  const transBinary = (expr: ts.BinaryExpression, env: Map<string, LeanType>): TypedExpr => {
    const op = expr.operatorToken.kind;
    const splitOps: [ts.SyntaxKind, string][] = [
      [ts.SyntaxKind.SlashToken, "/"],
      [ts.SyntaxKind.AsteriskAsteriskToken, "**"],
    ];
    for (const [kind, text] of splitOps) {
      if (op === kind) fail(expr, `'${text}' is not in the subset: JS ${text === "/" ? "division" : "exponent"} semantics differ from Lean's and need dedicated modelling (roadmap)`);
    }
    const l = transExpr(expr.left, env);
    const r = transExpr(expr.right, env);
    const needInt = (what: string): void => {
      if (l.type !== "Int" || r.type !== "Int") fail(expr, `${what} needs Int operands (got ${leanTypeCode(l.type)} and ${leanTypeCode(r.type)})`);
    };
    const needBool = (what: string): void => {
      if (l.type !== "Bool" || r.type !== "Bool") fail(expr, `${what} needs Bool operands (got ${leanTypeCode(l.type)} and ${leanTypeCode(r.type)})`);
    };
    switch (op) {
      case ts.SyntaxKind.PlusToken:
        if (l.type === "String" && r.type === "String") return { code: `(${l.code} ++ ${r.code})`, type: "String" };
        needInt("'+'"); return { code: `(${l.code} + ${r.code})`, type: "Int" };
      case ts.SyntaxKind.MinusToken: needInt("'-'"); return { code: `(${l.code} - ${r.code})`, type: "Int" };
      case ts.SyntaxKind.AsteriskToken: needInt("'*'"); return { code: `(${l.code} * ${r.code})`, type: "Int" };
      case ts.SyntaxKind.PercentToken: {
        needInt("'%'");
        const dv = literalIntValue(expr.right);
        if (dv === undefined) return fail(expr.right, "'%' needs a nonzero integer-literal divisor in the subset (modelled by tsRem with JS sign-of-dividend semantics)");
        if (dv === 0) return fail(expr.right, "'% 0' is NaN in JS and outside the Int model");
        return { code: `(tsRem ${l.code} ${r.code})`, type: "Int" };
      }
      case ts.SyntaxKind.LessThanToken: needInt("'<'"); return { code: `(decide (${l.code} < ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.LessThanEqualsToken: needInt("'<='"); return { code: `(decide (${l.code} ≤ ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.GreaterThanToken: needInt("'>'"); return { code: `(decide (${l.code} > ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.GreaterThanEqualsToken: needInt("'>='"); return { code: `(decide (${l.code} ≥ ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.EqualsEqualsToken:
      case ts.SyntaxKind.EqualsEqualsEqualsToken:
        if (!sameLeanType(l.type, r.type)) fail(expr, `equality operands must have the same type (got ${leanTypeCode(l.type)} and ${leanTypeCode(r.type)})`);
        if (isFunType(l.type)) fail(expr, "equality on functions is not supported");
        return { code: `(decide (${l.code} = ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.ExclamationEqualsToken:
      case ts.SyntaxKind.ExclamationEqualsEqualsToken:
        if (!sameLeanType(l.type, r.type)) fail(expr, `equality operands must have the same type (got ${leanTypeCode(l.type)} and ${leanTypeCode(r.type)})`);
        if (isFunType(l.type)) fail(expr, "equality on functions is not supported");
        return { code: `(decide (${l.code} ≠ ${r.code}))`, type: "Bool" };
      case ts.SyntaxKind.AmpersandAmpersandToken:
        if (l.type === "String" && r.type === "String") return { code: `(if (decide (${l.code} = "")) then ${l.code} else ${r.code})`, type: "String" };
        needBool("'&&'"); return { code: `(${l.code} && ${r.code})`, type: "Bool" };
      case ts.SyntaxKind.BarBarToken:
        if (l.type === "String" && r.type === "String") return { code: `(if (decide (${l.code} = "")) then ${r.code} else ${l.code})`, type: "String" };
        needBool("'||'"); return { code: `(${l.code} || ${r.code})`, type: "Bool" };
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
      if (!retExpr) return fail(first, "bare 'return;' is not supported (v1 functions return a value)");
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
        if (annotated && !sameLeanType(annotated, init.type)) fail(decl, `variable '${declName.text}' is annotated ${leanTypeCode(annotated)} but its initializer is ${leanTypeCode(init.type)}`);
        const env2 = new Map(env);
        env2.set(declName.text, init.type);
        const inner = go(i + 1, env2);
        return { code: `(let ${leanIdent(declName.text)} : ${leanTypeCode(init.type)} := ${init.code}; ${inner.code})`, type: inner.type };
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
      if (!sameLeanType(thenT.type, elseT.type)) fail(first, `'if' branches must have the same type (got ${leanTypeCode(thenT.type)} and ${leanTypeCode(elseT.type)})`);
      return { code: `(if ${cond.code} then ${thenT.code} else ${elseT.code})`, type: thenT.type };
    }
    if (ts.isBlock(first)) return transStmts([...first.statements, ...rest], envIn);
    return fail(first, "unsupported statement in v1 subset (only const/let declarations, return, if/else and blocks)");
  };

  // ---- translate top-level literal tables (globals) -------------------------
  const isLiteralish = (e: ts.Expression, allowed: Set<string>): boolean => {
    if (ts.isStringLiteral(e) || ts.isNumericLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return true;
    if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return true;
    if (ts.isIdentifier(e)) return allowed.has(e.text);
    if (ts.isParenthesizedExpression(e)) return isLiteralish(e.expression, allowed);
    if (ts.isPrefixUnaryExpression(e) && (e.operator === ts.SyntaxKind.MinusToken || e.operator === ts.SyntaxKind.PlusToken)) {
      return isLiteralish(e.operand, allowed);
    }
    if (ts.isArrayLiteralExpression(e)) return e.elements.every((el) => isLiteralish(el, allowed));
    if (ts.isTemplateExpression(e)) return e.templateSpans.every((s) => isLiteralish(s.expression, allowed));
    if (ts.isAsExpression(e) || ts.isTypeAssertionExpression(e) || ts.isNonNullExpression(e)) return isLiteralish(e.expression, allowed);
    return false;
  };
  const globalDefs: string[] = [];
  const constLeanNames: string[] = [];
  for (const gd of globalDecls) {
    if (globals.has(gd.name)) fail(gd.node, `duplicate top-level const '${gd.name}'`);
    if (fnLikes.has(gd.name)) fail(gd.node, `'${gd.name}' is both a function and a top-level const`);
    if (imports.has(gd.name)) fail(gd.node, `'${gd.name}' is both imported and a top-level const`);
    if (!isLiteralish(gd.init, new Set(globals.keys()))) {
      fail(gd.node, `top-level const '${gd.name}' must be a literal table (literal arrays/strings/numbers, optionally referencing earlier consts)`);
    }
    const initT = transExpr(gd.init, new Map([...globals].map(([n, v]) => [n, v.type])));
    const annotated = annotationType(gd.typeNode, `const '${gd.name}'`, gd.node);
    if (annotated && !sameLeanType(annotated, initT.type)) {
      fail(gd.node, `const '${gd.name}' is annotated ${leanTypeCode(annotated)} but its initializer is ${leanTypeCode(initT.type)}`);
    }
    const t = annotated ?? initT.type;
    if (isFunType(t)) fail(gd.node, `top-level const '${gd.name}' cannot hold a function`);
    globals.set(gd.name, { type: t });
    constLeanNames.push(`${prefix}${leanIdent(gd.name)}`);
    globalDefs.push(`def ${prefix}${leanIdent(gd.name)} : ${leanTypeCode(t)} := ${initT.code}`);
  }

  // ---- translate functions in callee-first order ---------------------------
  const functions: FnMeta[] = [];
  const defs: string[] = [];
  for (const name of order) {
    const fn = fnLikes.get(name)!;
    const sig = sigs.get(name)!;
    const env = new Map<string, LeanType>(sig.params.map((p) => [p.tsName, p.type]));
    const body = ts.isBlock(fn.body) ? transStmts(fn.body.statements, env) : transExpr(fn.body, env);
    if (sig.annotatedReturn && !sameLeanType(sig.annotatedReturn, body.type)) {
      fail(fn.node, `'${name}' is annotated to return ${leanTypeCode(sig.annotatedReturn)} but its body returns ${leanTypeCode(body.type)}`);
    }
    if (isFunType(body.type)) {
      fail(fn.node, `'${name}' returns a function (partial application); functions returning functions are not supported`);
    }
    sig.returnType = sig.annotatedReturn ?? body.type;
    const leanName = `${prefix}${leanIdent(name)}`;
    const paramsCode = sig.params.map((p) => `(${p.leanName} : ${leanTypeCode(p.type)})`).join(" ");
    defs.push(paramsCode ? `def ${leanName} ${paramsCode} : ${leanTypeCode(sig.returnType)} := ${body.code}` : `def ${leanName} : ${leanTypeCode(sig.returnType)} := ${body.code}`);
    functions.push({ tsName: name, leanName, params: sig.params, returnType: sig.returnType });
  }

  return {
    prefix,
    functions,
    consts: constLeanNames,
    entry: functions.find((f) => f.tsName === entryName)!,
    defsCode: [...globalDefs, ...defs].join("\n\n"),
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
