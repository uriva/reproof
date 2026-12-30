// Pure typed Python subset -> Lean 4.36 translator.
//
// Targets the exact same `TranslatedUnit` & `LeanType` IR as `translate.ts`,
// so `proof.ts` (all loop/list/string/option lemmas, proof search, Lean runner,
// and axiom checking), `prove.ts`, and `diff.ts` are 100% shared across TS and Python.
//
// Deliberately strict: anything outside the modelled subset throws `TranslateError`,
// never a silent mistranslation.

import {
  exceptType,
  funType,
  isExceptType,
  isFunType,
  isListType,
  isOptionType,
  isProdType,
  jsSetType,
  leanTypeCode,
  listType,
  optionType,
  prodType,
  sameLeanType,
  type LeanType,
} from "../../types.js";
import { TranslateError, type FnMeta, type ParamMeta, type TranslatedUnit } from "../../translate.js";
import { parsePythonAst, type PyAstNode } from "./py-ast.js";

const LEAN_KEYWORDS = new Set([
  "def", "let", "in", "match", "if", "then", "else", "type", "theorem",
  "example", "lemma", "instance", "class", "structure", "inductive",
  "namespace", "open", "variable", "variables", "axiom", "constant",
  "opaque", "partial", "mutual", "where", "with", "do", "for", "return",
  "try", "catch", "throw", "unfold", "simp", "intro", "exact", "apply",
  "some", "none", "end", "prefix", "infix", "infixl", "infixr", "postfix",
  "syntax", "macro", "notation", "fun", "by", "have", "show", "from",
  "import", "section", "attribute", "deriving",
  "min", "max", "Int", "Nat", "Bool", "String", "List", "Option", "Except",
  "Unit", "Char", "Prod", "Sum", "Type", "Prop", "true", "false",
  "id", "not", "and", "or", "decide", "abs",
]);

function safeLeanIdent(name: string): string {
  const clean = name.replace(/[^A-Za-z0-9_]/g, "_");
  if (!clean || /^[0-9]/.test(clean) || LEAN_KEYWORDS.has(clean)) return `v_${clean}`;
  return clean;
}

interface TypedExpr {
  code: string;
  type: LeanType;
}

interface PyConstEntry {
  name: string;
  leanName: string;
  type: LeanType;
  code: string;
}

interface PyFnDecl {
  name: string;
  params: Array<{ name: string; type: LeanType }>;
  returnType: LeanType;
  body: PyAstNode[];
  hasRaise: boolean;
}

function asNodes(v: unknown): PyAstNode[] {
  return Array.isArray(v) ? (v as PyAstNode[]) : [];
}

function asNode(v: unknown): PyAstNode | null {
  return v && typeof v === "object" && "_type" in v ? (v as PyAstNode) : null;
}

function isDocstringStmt(stmt: PyAstNode): boolean {
  if (stmt._type !== "Expr") return false;
  const val = asNode(stmt.value);
  return Boolean(val && val._type === "Constant" && typeof val.value === "string");
}

function astContainsRaise(nodes: PyAstNode[]): boolean {
  let found = false;
  const visit = (n: unknown): void => {
    if (found || !n || typeof n !== "object") return;
    if (Array.isArray(n)) {
      for (const item of n) visit(item);
      return;
    }
    const obj = n as PyAstNode;
    if (obj._type === "Raise" || obj._type === "Try") {
      found = true;
      return;
    }
    if (obj._type === "FunctionDef" || obj._type === "AsyncFunctionDef" || obj._type === "ClassDef") return;
    for (const [k, v] of Object.entries(obj)) {
      if (k === "_type" || k === "lineno" || k === "end_lineno") continue;
      visit(v);
    }
  };
  for (const s of nodes) visit(s);
  return found;
}

export function pythonSourceHasRaise(source: string, entry: string): boolean {
  try {
    const mod = parsePythonAst(source);
    const fn = findPyFunctionAst(mod, entry);
    if (!fn) return false;
    return astContainsRaise(asNodes(fn.body));
  } catch {
    return false;
  }
}

export function listPythonTopLevelFunctions(source: string): string[] {
  try {
    const mod = parsePythonAst(source);
    const names: string[] = [];
    for (const stmt of asNodes(mod.body)) {
      if (stmt._type === "FunctionDef" && typeof stmt.name === "string") {
        names.push(stmt.name);
      } else if (stmt._type === "ClassDef" && typeof stmt.name === "string") {
        for (const m of asNodes(stmt.body)) {
          if (m._type === "FunctionDef" && typeof m.name === "string") {
            names.push(`${stmt.name}.${m.name}`);
          }
        }
      }
    }
    return names;
  } catch {
    return [];
  }
}

function findPyFunctionAst(mod: PyAstNode, entry: string): PyAstNode | null {
  const dot = entry.indexOf(".");
  const dunder = entry.indexOf("__");
  let clsName: string | null = null;
  let methodName = entry;
  if (dot !== -1) {
    clsName = entry.slice(0, dot);
    methodName = entry.slice(dot + 1);
  } else if (dunder > 0 && !entry.startsWith("__")) {
    clsName = entry.slice(0, dunder);
    methodName = entry.slice(dunder + 2);
  }

  for (const stmt of asNodes(mod.body)) {
    if (!clsName && stmt._type === "FunctionDef" && stmt.name === methodName) {
      return stmt;
    }
    if (clsName && stmt._type === "ClassDef" && stmt.name === clsName) {
      for (const m of asNodes(stmt.body)) {
        if (m._type === "FunctionDef" && m.name === methodName) return m;
      }
    }
  }
  return null;
}

function parsePyTypeAnnotation(ann: PyAstNode | null): LeanType {
  if (!ann) {
    throw new TranslateError("missing Python type annotation (add PEP-484 type hints for full-function Lean proofs)");
  }
  if (ann._type === "Constant") {
    if (ann.value === null) return "Unit";
    if (typeof ann.value === "string") {
      // Stringified forward-ref annotation like "int"
      const inner = parsePythonAst(ann.value);
      const body = asNodes(inner.body);
      if (body.length === 1 && body[0]!._type === "Expr") {
        return parsePyTypeAnnotation(asNode(body[0]!.value));
      }
    }
    throw new TranslateError(`unsupported constant type annotation '${String(ann.value)}'`);
  }
  if (ann._type === "Name") {
    const id = String(ann.id);
    if (id === "int") return "Int";
    if (id === "bool") return "Bool";
    if (id === "str") return "String";
    if (id === "None") return "Unit";
    throw new TranslateError(`unsupported Python type '${id}'`);
  }
  if (ann._type === "Attribute") {
    // e.g. `t.Optional`, `typing.List` handled in Subscript; bare `t.Any` unsupported
    throw new TranslateError(`unsupported qualified Python type '${String(ann.attr)}'`);
  }
  if (ann._type === "BinOp" && asNode(ann.op)?._type === "BitOr") {
    // PEP 604 `T | None` or `None | T`
    const left = asNode(ann.left);
    const right = asNode(ann.right);
    const isNoneNode = (n: PyAstNode | null): boolean =>
      Boolean(n && ((n._type === "Constant" && n.value === null) || (n._type === "Name" && n.id === "None")));
    if (isNoneNode(right)) return optionType(parsePyTypeAnnotation(left));
    if (isNoneNode(left)) return optionType(parsePyTypeAnnotation(right));
    throw new TranslateError("unsupported Python union type (only `T | None` is supported)");
  }
  if (ann._type === "Subscript") {
    const val = asNode(ann.value);
    const slice = asNode(ann.slice);
    const baseName =
      val?._type === "Name"
        ? String(val.id)
        : val?._type === "Attribute"
          ? String(val.attr)
          : "";

    if (baseName === "list" || baseName === "List" || baseName === "Sequence" || baseName === "Iterable") {
      return listType(parsePyTypeAnnotation(slice));
    }
    if (baseName === "set" || baseName === "Set" || baseName === "frozenset" || baseName === "FrozenSet") {
      return jsSetType(parsePyTypeAnnotation(slice));
    }
    if (baseName === "Optional") {
      return optionType(parsePyTypeAnnotation(slice));
    }
    if (baseName === "Union" && slice?._type === "Tuple") {
      const elts = asNodes(slice.elts);
      const nonNone = elts.filter((e) => !(e._type === "Constant" && e.value === null) && !(e._type === "Name" && e.id === "None"));
      if (elts.length === 2 && nonNone.length === 1) {
        return optionType(parsePyTypeAnnotation(nonNone[0]!));
      }
      throw new TranslateError("unsupported Union[...] type (only Optional[T] / T | None is supported)");
    }
    if (baseName === "tuple" || baseName === "Tuple") {
      if (slice?._type === "Tuple") {
        const elts = asNodes(slice.elts);
        if (elts.length === 2 && elts[1]!._type === "Constant" && typeof elts[1]!.value === "object" && elts[1]!.value !== null && "_ellipsis" in (elts[1]!.value as Record<string, unknown>)) {
          return listType(parsePyTypeAnnotation(elts[0]!));
        }
        if (elts.length === 0) return "Unit";
        let t = parsePyTypeAnnotation(elts[elts.length - 1]!);
        for (let i = elts.length - 2; i >= 0; i -= 1) {
          t = prodType(parsePyTypeAnnotation(elts[i]!), t);
        }
        return t;
      }
      return parsePyTypeAnnotation(slice);
    }
    if (baseName === "dict" || baseName === "Dict" || baseName === "Mapping") {
      if (slice?._type === "Tuple") {
        const elts = asNodes(slice.elts);
        if (elts.length === 2) {
          return listType(prodType(parsePyTypeAnnotation(elts[0]!), parsePyTypeAnnotation(elts[1]!)));
        }
      }
      throw new TranslateError("dict type must specify both key and value types: dict[K, V]");
    }
    if (baseName === "Callable" && slice?._type === "Tuple") {
      const elts = asNodes(slice.elts);
      if (elts.length === 2 && elts[0]!._type === "List") {
        const argElts = asNodes(elts[0]!.elts);
        if (argElts.length === 1) {
          return funType(parsePyTypeAnnotation(argElts[0]!), parsePyTypeAnnotation(elts[1]!));
        }
      }
      throw new TranslateError("only single-argument Callable[[A], R] is supported");
    }
    throw new TranslateError(`unsupported generic Python type '${baseName}[...]'`);
  }
  throw new TranslateError(`unsupported Python type annotation node '${ann._type}'`);
}

function defaultValCode(t: LeanType): string {
  if (t === "Int") return "0";
  if (t === "Bool") return "false";
  if (t === "String") return '""';
  if (t === "Unit") return "()";
  if (isOptionType(t)) return "none";
  if (isListType(t)) return "[]";
  if (isProdType(t)) return `(${defaultValCode(t.fst)}, ${defaultValCode(t.snd)})`;
  throw new TranslateError(`cannot synthesize default value for type ${leanTypeCode(t)}`);
}

function tupleCode(items: string[]): string {
  if (items.length === 0) return "()";
  if (items.length === 1) return items[0]!;
  let code = items[items.length - 1]!;
  for (let i = items.length - 2; i >= 0; i -= 1) {
    code = `(${items[i]!}, ${code})`;
  }
  return code;
}

function tupleTypeOf(types: LeanType[]): LeanType {
  if (types.length === 0) return "Unit";
  if (types.length === 1) return types[0]!;
  let t = types[types.length - 1]!;
  for (let i = types.length - 2; i >= 0; i -= 1) {
    t = prodType(types[i]!, t);
  }
  return t;
}

function tupleProjCode(base: string, idx: number, total: number): string {
  if (total === 1) return base;
  let cur = base;
  for (let i = 0; i < idx; i += 1) cur = `${cur}.2`;
  if (idx < total - 1) cur = `${cur}.1`;
  return cur;
}

function isPureSimpleExpr(node: PyAstNode): boolean {
  return node._type === "Name" || node._type === "Constant";
}

interface EnvEntry {
  leanCode: string;
  type: LeanType;
}

interface TranslateCtx {
  prefix: string;
  fns: Map<string, PyFnDecl>;
  consts: Map<string, PyConstEntry>;
  usedFns: Set<string>;
  usedConsts: Set<string>;
  enableExceptions: boolean;
  freshCounter: number;
}

function freshVar(ctx: TranslateCtx, base: string): string {
  ctx.freshCounter += 1;
  return `_${base}_${ctx.freshCounter}`;
}

function coerceToOption(e: TypedExpr, targetElem: LeanType): TypedExpr {
  if (isOptionType(e.type) && sameLeanType(e.type.elem, targetElem)) return e;
  if (sameLeanType(e.type, targetElem)) {
    return { code: `(some ${e.code})`, type: optionType(targetElem) };
  }
  throw new TranslateError(`type mismatch: expected ${leanTypeCode(optionType(targetElem))}, got ${leanTypeCode(e.type)}`);
}

function coerceToExpected(e: TypedExpr, expected?: LeanType): TypedExpr {
  if (!expected) return e;
  if (sameLeanType(e.type, expected)) return e;
  if (isOptionType(expected)) {
    if (e.code === "(none : Option _)" || e.type === "Unit") {
      if (e.code === "()") {
        return { code: `(none : ${leanTypeCode(expected)})`, type: expected };
      }
    }
    if (sameLeanType(e.type, expected.elem)) {
      return { code: `(some ${e.code})`, type: expected };
    }
  }
  if (isListType(expected) && e.code === "[]") {
    return { code: `([] : ${leanTypeCode(expected)})`, type: expected };
  }
  if (isExceptType(expected) && sameLeanType(e.type, expected.elem)) {
    return { code: `(Except.ok ${e.code} : ${leanTypeCode(expected)})`, type: expected };
  }
  throw new TranslateError(`type mismatch: expected ${leanTypeCode(expected)}, got ${leanTypeCode(e.type)}`);
}

function translateRangeCall(args: PyAstNode[], env: Map<string, EnvEntry>, ctx: TranslateCtx): TypedExpr {
  if (args.length === 1) {
    const stop = coerceToExpected(translateExpr(args[0]!, env, ctx, "Int"), "Int");
    return { code: `(tsRange 0 ${stop.code})`, type: listType("Int") };
  }
  if (args.length === 2) {
    const start = coerceToExpected(translateExpr(args[0]!, env, ctx, "Int"), "Int");
    const stop = coerceToExpected(translateExpr(args[1]!, env, ctx, "Int"), "Int");
    return { code: `(tsRange ${start.code} ${stop.code})`, type: listType("Int") };
  }
  if (args.length === 3) {
    const start = coerceToExpected(translateExpr(args[0]!, env, ctx, "Int"), "Int");
    const stop = coerceToExpected(translateExpr(args[1]!, env, ctx, "Int"), "Int");
    const stepNode = args[2]!;
    let stepVal: number | null = null;
    if (stepNode._type === "Constant" && typeof stepNode.value === "number") stepVal = stepNode.value;
    else if (stepNode._type === "UnaryOp" && asNode(stepNode.op)?._type === "USub") {
      const opd = asNode(stepNode.operand);
      if (opd?._type === "Constant" && typeof opd.value === "number") stepVal = -opd.value;
    }
    if (stepVal === 1) return { code: `(tsRange ${start.code} ${stop.code})`, type: listType("Int") };
    if (stepVal === -1) return { code: `(tsRangeDown ${start.code} ${stop.code})`, type: listType("Int") };
    throw new TranslateError(`unsupported range() step (only step 1 and -1 are supported)`);
  }
  throw new TranslateError("range() expects 1 to 3 arguments");
}

function translateSingleCompare(
  opName: string,
  left: TypedExpr,
  right: TypedExpr,
): TypedExpr {
  if (opName === "Is" || opName === "IsNot") {
    const negate = opName === "IsNot";
    if (isOptionType(left.type) && right.type === "Unit" && right.code === "()") {
      return {
        code: negate ? `(${left.code}.isSome)` : `(${left.code}.isNone)`,
        type: "Bool",
      };
    }
    if (isOptionType(right.type) && left.type === "Unit" && left.code === "()") {
      return {
        code: negate ? `(${right.code}.isSome)` : `(${right.code}.isNone)`,
        type: "Bool",
      };
    }
    if (left.type === "Bool" && right.type === "Bool") {
      return {
        code: negate ? `(decide (${left.code} ≠ ${right.code}))` : `(decide (${left.code} = ${right.code}))`,
        type: "Bool",
      };
    }
    throw new TranslateError(`unsupported '${opName}' comparison on ${leanTypeCode(left.type)} and ${leanTypeCode(right.type)}`);
  }

  if (opName === "Eq" || opName === "NotEq") {
    // Allow `opt == None` / `opt != None` safely
    if (isOptionType(left.type) && right.type === "Unit" && right.code === "()") {
      return { code: opName === "Eq" ? `(${left.code}.isNone)` : `(${left.code}.isSome)`, type: "Bool" };
    }
    if (isOptionType(right.type) && left.type === "Unit" && left.code === "()") {
      return { code: opName === "Eq" ? `(${right.code}.isNone)` : `(${right.code}.isSome)`, type: "Bool" };
    }
    if (!sameLeanType(left.type, right.type)) {
      throw new TranslateError(`cannot compare ${leanTypeCode(left.type)} with ${leanTypeCode(right.type)}`);
    }
    return {
      code: opName === "Eq" ? `(decide (${left.code} = ${right.code}))` : `(decide (${left.code} ≠ ${right.code}))`,
      type: "Bool",
    };
  }

  if (opName === "Lt" || opName === "LtE" || opName === "Gt" || opName === "GtE") {
    if ((left.type === "Int" && right.type === "Int") || (left.type === "String" && right.type === "String")) {
      const sym = opName === "Lt" ? "<" : opName === "LtE" ? "≤" : opName === "Gt" ? ">" : "≥";
      return { code: `(decide (${left.code} ${sym} ${right.code}))`, type: "Bool" };
    }
    throw new TranslateError(`ordering comparison '${opName}' requires Int or String`);
  }

  if (opName === "In" || opName === "NotIn") {
    const neg = opName === "NotIn";
    if (left.type === "String" && right.type === "String") {
      const base = `(tsStringIncludes ${right.code} ${left.code})`;
      return { code: neg ? `(!${base})` : base, type: "Bool" };
    }
    if (isListType(right.type)) {
      // Check if dict (List (K × V)) membership on key
      if (isProdType(right.type.elem) && sameLeanType(left.type, right.type.elem.fst)) {
        const base = `(tsMapHas ${right.code} ${left.code})`;
        return { code: neg ? `(!${base})` : base, type: "Bool" };
      }
      if (sameLeanType(left.type, right.type.elem)) {
        const base = `(${right.code}.any (fun _e => decide (_e = ${left.code})))`;
        return { code: neg ? `(!${base})` : base, type: "Bool" };
      }
    }
    if (typeof right.type !== "string" && right.type.kind === "jsSet" && sameLeanType(left.type, right.type.elem)) {
      const base = `(${right.code}.any (fun _e => decide (_e = ${left.code})))`;
      return { code: neg ? `(!${base})` : base, type: "Bool" };
    }
    throw new TranslateError(`unsupported '${opName}' on ${leanTypeCode(left.type)} and ${leanTypeCode(right.type)}`);
  }

  throw new TranslateError(`unsupported Python comparison operator '${opName}'`);
}

function translateExpr(
  node: PyAstNode,
  env: Map<string, EnvEntry>,
  ctx: TranslateCtx,
  expected?: LeanType,
): TypedExpr {
  switch (node._type) {
    case "Constant": {
      const v = node.value;
      if (typeof v === "boolean") return { code: v ? "true" : "false", type: "Bool" };
      if (typeof v === "number") {
        if (!Number.isInteger(v)) throw new TranslateError("floating-point numbers are outside the exact integer Lean subset");
        return { code: v < 0 ? `(${v} : Int)` : `(${v} : Int)`, type: "Int" };
      }
      if (typeof v === "string") return { code: JSON.stringify(v), type: "String" };
      if (v === null) {
        if (expected && isOptionType(expected)) {
          return { code: `(none : ${leanTypeCode(expected)})`, type: expected };
        }
        return { code: "()", type: "Unit" };
      }
      throw new TranslateError(`unsupported Python constant '${String(v)}'`);
    }

    case "Name": {
      const id = String(node.id);
      const local = env.get(id);
      if (local) return { code: local.leanCode, type: local.type };
      const c = ctx.consts.get(id);
      if (c) {
        ctx.usedConsts.add(id);
        return { code: c.leanName, type: c.type };
      }
      throw new TranslateError(`unbound Python identifier '${id}'`);
    }

    case "UnaryOp": {
      const opType = asNode(node.op)?._type;
      const operand = asNode(node.operand)!;
      if (opType === "Not") {
        const inner = translateExpr(operand, env, ctx, "Bool");
        if (inner.type === "Bool") return { code: `(!${inner.code})`, type: "Bool" };
        if (isListType(inner.type)) return { code: `(${inner.code}.isEmpty)`, type: "Bool" };
        if (inner.type === "String") return { code: `(decide (${inner.code} = ""))`, type: "Bool" };
        if (inner.type === "Int") return { code: `(decide (${inner.code} = 0))`, type: "Bool" };
        if (isOptionType(inner.type)) return { code: `(${inner.code}.isNone)`, type: "Bool" };
        throw new TranslateError(`unsupported 'not' on ${leanTypeCode(inner.type)}`);
      }
      if (opType === "USub") {
        const inner = coerceToExpected(translateExpr(operand, env, ctx, "Int"), "Int");
        return { code: `(-${inner.code})`, type: "Int" };
      }
      if (opType === "UAdd") {
        return coerceToExpected(translateExpr(operand, env, ctx, "Int"), "Int");
      }
      throw new TranslateError(`unsupported unary operator '${String(opType)}'`);
    }

    case "BinOp": {
      const opType = asNode(node.op)?._type;
      const left = translateExpr(asNode(node.left)!, env, ctx);
      const right = translateExpr(asNode(node.right)!, env, ctx, left.type);
      if (opType === "Add") {
        if (left.type === "Int" && right.type === "Int") return { code: `(${left.code} + ${right.code})`, type: "Int" };
        if (left.type === "String" && right.type === "String") return { code: `(${left.code} ++ ${right.code})`, type: "String" };
        if (isListType(left.type) && sameLeanType(left.type, right.type)) {
          return { code: `(${left.code} ++ ${right.code})`, type: left.type };
        }
        throw new TranslateError(`unsupported '+' on ${leanTypeCode(left.type)} and ${leanTypeCode(right.type)}`);
      }
      if (opType === "Sub" && left.type === "Int" && right.type === "Int") {
        return { code: `(${left.code} - ${right.code})`, type: "Int" };
      }
      if (opType === "Mult" && left.type === "Int" && right.type === "Int") {
        return { code: `(${left.code} * ${right.code})`, type: "Int" };
      }
      if (opType === "FloorDiv" && left.type === "Int" && right.type === "Int") {
        return { code: `(tsFloorDiv ${left.code} ${right.code})`, type: "Int" };
      }
      if (opType === "Mod" && left.type === "Int" && right.type === "Int") {
        return { code: `(pyMod ${left.code} ${right.code})`, type: "Int" };
      }
      throw new TranslateError(`unsupported binary operator '${String(opType)}' on ${leanTypeCode(left.type)} and ${leanTypeCode(right.type)}`);
    }

    case "BoolOp": {
      const opType = asNode(node.op)?._type;
      const vals = asNodes(node.values);
      if (vals.length < 2) throw new TranslateError("invalid BoolOp");
      const translated = vals.map((v) => translateExpr(v, env, ctx, "Bool"));
      if (translated.every((t) => t.type === "Bool")) {
        const opSym = opType === "And" ? "&&" : "||";
        return {
          code: translated.slice(1).reduce((acc, cur) => `(${acc} ${opSym} ${cur.code})`, translated[0]!.code),
          type: "Bool",
        };
      }
      throw new TranslateError(`'${opType === "And" ? "and" : "or"}' requires Bool operands (got ${translated.map((t) => leanTypeCode(t.type)).join(", ")})`);
    }

    case "Compare": {
      const ops = asNodes(node.ops);
      const comparators = asNodes(node.comparators);
      const leftNode = asNode(node.left)!;
      if (ops.length !== comparators.length || ops.length === 0) {
        throw new TranslateError("malformed Python Compare node");
      }
      if (ops.length === 1) {
        const l = translateExpr(leftNode, env, ctx);
        const r = translateExpr(comparators[0]!, env, ctx);
        return translateSingleCompare(ops[0]!._type, l, r);
      }
      // Chained comparison `a < b < c` — bind intermediate expressions once via `let` if needed
      const chainNodes = [leftNode, ...comparators];
      for (let i = 1; i < chainNodes.length - 1; i += 1) {
        if (!isPureSimpleExpr(chainNodes[i]!)) {
          throw new TranslateError("chained comparison with non-trivial middle expression is not yet supported");
        }
      }
      const chainExprs = chainNodes.map((n) => translateExpr(n, env, ctx));
      let acc = translateSingleCompare(ops[0]!._type, chainExprs[0]!, chainExprs[1]!);
      for (let i = 1; i < ops.length; i += 1) {
        const step = translateSingleCompare(ops[i]!._type, chainExprs[i]!, chainExprs[i + 1]!);
        acc = { code: `(${acc.code} && ${step.code})`, type: "Bool" };
      }
      return acc;
    }

    case "IfExp": {
      const test = translateExpr(asNode(node.test)!, env, ctx, "Bool");
      if (test.type !== "Bool") throw new TranslateError(`ternary condition must be Bool, got ${leanTypeCode(test.type)}`);
      const body = translateExpr(asNode(node.body)!, env, ctx, expected);
      const orelse = translateExpr(asNode(node.orelse)!, env, ctx, expected ?? body.type);
      const resType = expected ?? (isOptionType(body.type) ? body.type : isOptionType(orelse.type) ? orelse.type : body.type);
      const bCoerced = coerceToExpected(body, resType);
      const eCoerced = coerceToExpected(orelse, resType);
      return {
        code: `(if ${test.code} = true then ${bCoerced.code} else ${eCoerced.code})`,
        type: resType,
      };
    }

    case "List": {
      const elts = asNodes(node.elts);
      if (elts.length === 0) {
        if (expected && isListType(expected)) {
          return { code: `([] : ${leanTypeCode(expected)})`, type: expected };
        }
        throw new TranslateError("empty list literal [] requires an explicit type annotation");
      }
      const elemExpected = expected && isListType(expected) ? expected.elem : undefined;
      const items = elts.map((e) => translateExpr(e, env, ctx, elemExpected));
      const elemType = elemExpected ?? items[0]!.type;
      const coerced = items.map((it) => coerceToExpected(it, elemType));
      return { code: `[${coerced.map((c) => c.code).join(", ")}]`, type: listType(elemType) };
    }

    case "Tuple": {
      const elts = asNodes(node.elts);
      if (elts.length === 0) return { code: "()", type: "Unit" };
      const items = elts.map((e) => translateExpr(e, env, ctx));
      return {
        code: tupleCode(items.map((i) => i.code)),
        type: tupleTypeOf(items.map((i) => i.type)),
      };
    }

    case "Set": {
      const elts = asNodes(node.elts);
      if (elts.length === 0) throw new TranslateError("empty set literal requires a type annotation");
      const items = elts.map((e) => translateExpr(e, env, ctx));
      const elemType = items[0]!.type;
      return { code: `[${items.map((i) => coerceToExpected(i, elemType).code).join(", ")}]`, type: jsSetType(elemType) };
    }

    case "Dict": {
      const keys = asNodes(node.keys);
      const values = asNodes(node.values);
      if (keys.length === 0) {
        if (expected && isListType(expected)) {
          return { code: `([] : ${leanTypeCode(expected)})`, type: expected };
        }
        throw new TranslateError("empty dict literal {} requires an explicit dict[K, V] type annotation");
      }
      const pairs: string[] = [];
      let kType: LeanType | undefined;
      let vType: LeanType | undefined;
      if (expected && isListType(expected) && isProdType(expected.elem)) {
        kType = expected.elem.fst;
        vType = expected.elem.snd;
      }
      for (let i = 0; i < keys.length; i += 1) {
        const k = translateExpr(keys[i]!, env, ctx, kType);
        const v = translateExpr(values[i]!, env, ctx, vType);
        kType ??= k.type;
        vType ??= v.type;
        pairs.push(`(${coerceToExpected(k, kType).code}, ${coerceToExpected(v, vType).code})`);
      }
      return { code: `[${pairs.join(", ")}]`, type: listType(prodType(kType!, vType!)) };
    }

    case "Subscript": {
      const target = translateExpr(asNode(node.value)!, env, ctx);
      const slice = asNode(node.slice)!;
      if (slice._type === "Slice") {
        if (asNode(slice.step)) throw new TranslateError("slice step is not yet supported in Lean translation");
        const lowerNode = asNode(slice.lower);
        const upperNode = asNode(slice.upper);
        const loCode = lowerNode ? coerceToExpected(translateExpr(lowerNode, env, ctx, "Int"), "Int").code : "(0 : Int)";
        if (target.type === "String") {
          const hiCode = upperNode
            ? coerceToExpected(translateExpr(upperNode, env, ctx, "Int"), "Int").code
            : `(${target.code}.length : Int)`;
          return { code: `(tsSlice ${target.code} ${loCode} ${hiCode})`, type: "String" };
        }
        if (isListType(target.type)) {
          const hiCode = upperNode
            ? coerceToExpected(translateExpr(upperNode, env, ctx, "Int"), "Int").code
            : `(${target.code}.length : Int)`;
          return { code: `(tsListSlice ${target.code} ${loCode} ${hiCode})`, type: target.type };
        }
        throw new TranslateError(`slicing is only supported on str and list[T], got ${leanTypeCode(target.type)}`);
      }
      // Tuple constant indexing `t[0]`, `t[1]`
      if (isProdType(target.type) && slice._type === "Constant" && typeof slice.value === "number" && Number.isInteger(slice.value) && slice.value >= 0) {
        const flatTypes: LeanType[] = [];
        let cur: LeanType = target.type;
        while (isProdType(cur)) {
          flatTypes.push(cur.fst);
          cur = cur.snd;
        }
        flatTypes.push(cur);
        if (slice.value < flatTypes.length) {
          return {
            code: tupleProjCode(target.code, slice.value, flatTypes.length),
            type: flatTypes[slice.value]!,
          };
        }
      }
      throw new TranslateError(`direct subscript indexing on ${leanTypeCode(target.type)} can raise IndexError/KeyError; use slicing, .get(), or iteration`);
    }

    case "ListComp": {
      const generators = asNodes(node.generators);
      if (generators.length !== 1) throw new TranslateError("multi-clause list comprehensions are not supported");
      const gen = generators[0]!;
      if (gen.is_async) throw new TranslateError("async comprehensions are not supported");
      const targetNode = asNode(gen.target);
      if (!targetNode || targetNode._type !== "Name") {
        throw new TranslateError("only simple identifier loop targets are supported in comprehensions");
      }
      const iterExpr = translateExpr(asNode(gen.iter)!, env, ctx);
      if (!isListType(iterExpr.type)) {
        throw new TranslateError(`comprehension iterable must be list/range, got ${leanTypeCode(iterExpr.type)}`);
      }
      const varName = String(targetNode.id);
      const leanVar = safeLeanIdent(varName);
      const innerEnv = new Map(env);
      innerEnv.set(varName, { leanCode: leanVar, type: iterExpr.type.elem });
      let listCode = iterExpr.code;
      const ifs = asNodes(gen.ifs);
      for (const condNode of ifs) {
        const cond = coerceToExpected(translateExpr(condNode, innerEnv, ctx, "Bool"), "Bool");
        listCode = `(${listCode}.filter (fun (${leanVar} : ${leanTypeCode(iterExpr.type.elem)}) => ${cond.code}))`;
      }
      const elt = translateExpr(asNode(node.elt)!, innerEnv, ctx);
      if (elt.code === leanVar && sameLeanType(elt.type, iterExpr.type.elem)) {
        return { code: listCode, type: listType(elt.type) };
      }
      return {
        code: `(${listCode}.map (fun (${leanVar} : ${leanTypeCode(iterExpr.type.elem)}) => ${elt.code}))`,
        type: listType(elt.type),
      };
    }

    case "Call": {
      const keywords = asNodes(node.keywords);
      if (keywords.length > 0) throw new TranslateError("keyword arguments are not yet supported");
      const func = asNode(node.func)!;
      const args = asNodes(node.args);

      if (func._type === "Name") {
        const fnName = String(func.id);

        if (fnName === "range") return translateRangeCall(args, env, ctx);

        if (fnName === "len" && args.length === 1) {
          const arg = translateExpr(args[0]!, env, ctx);
          if (arg.type === "String" || isListType(arg.type) || (typeof arg.type !== "string" && arg.type.kind === "jsSet")) {
            return { code: `(${arg.code}.length : Int)`, type: "Int" };
          }
          throw new TranslateError(`len() unsupported on ${leanTypeCode(arg.type)}`);
        }

        if (fnName === "abs" && args.length === 1) {
          const arg = coerceToExpected(translateExpr(args[0]!, env, ctx, "Int"), "Int");
          return { code: `(Int.ofNat (${arg.code}).natAbs)`, type: "Int" };
        }

        if ((fnName === "min" || fnName === "max") && args.length === 2) {
          const a = coerceToExpected(translateExpr(args[0]!, env, ctx, "Int"), "Int");
          const b = coerceToExpected(translateExpr(args[1]!, env, ctx, "Int"), "Int");
          return { code: `(${fnName} ${a.code} ${b.code})`, type: "Int" };
        }

        if (fnName === "bool" && args.length === 1) {
          const arg = translateExpr(args[0]!, env, ctx);
          if (arg.type === "Bool") return arg;
          if (arg.type === "Int") return { code: `(decide (${arg.code} ≠ 0))`, type: "Bool" };
          if (arg.type === "String") return { code: `(decide (${arg.code} ≠ ""))`, type: "Bool" };
          if (isListType(arg.type)) return { code: `(!(${arg.code}.isEmpty))`, type: "Bool" };
          if (isOptionType(arg.type)) return { code: `(${arg.code}.isSome)`, type: "Bool" };
          throw new TranslateError(`bool() unsupported on ${leanTypeCode(arg.type)}`);
        }

        if (fnName === "str" && args.length === 1) {
          const arg = translateExpr(args[0]!, env, ctx);
          if (arg.type === "String") return arg;
          if (arg.type === "Int") return { code: `(toString ${arg.code})`, type: "String" };
          throw new TranslateError(`str() unsupported on ${leanTypeCode(arg.type)}`);
        }

        if ((fnName === "any" || fnName === "all") && args.length === 1) {
          const a0 = args[0]!;
          if (a0._type === "GeneratorExp") {
            const gens = asNodes(a0.generators);
            if (gens.length !== 1 || asNodes(gens[0]!.ifs).length > 1) {
              throw new TranslateError(`unsupported generator expression inside ${fnName}()`);
            }
            const gen = gens[0]!;
            const tgt = asNode(gen.target);
            if (!tgt || tgt._type !== "Name") throw new TranslateError(`non-identifier target in ${fnName}()`);
            const iter = translateExpr(asNode(gen.iter)!, env, ctx);
            if (!isListType(iter.type)) throw new TranslateError(`${fnName}() iterable must be list/range`);
            const kName = String(tgt.id);
            const leanK = safeLeanIdent(kName);
            const innerEnv = new Map(env);
            innerEnv.set(kName, { leanCode: leanK, type: iter.type.elem });
            let srcList = iter.code;
            const ifs = asNodes(gen.ifs);
            if (ifs.length === 1) {
              const c = coerceToExpected(translateExpr(ifs[0]!, innerEnv, ctx, "Bool"), "Bool");
              srcList = `(${srcList}.filter (fun (${leanK} : ${leanTypeCode(iter.type.elem)}) => ${c.code}))`;
            }
            const pred = coerceToExpected(translateExpr(asNode(a0.elt)!, innerEnv, ctx, "Bool"), "Bool");
            return {
              code: `(${srcList}.${fnName} (fun (${leanK} : ${leanTypeCode(iter.type.elem)}) => ${pred.code}))`,
              type: "Bool",
            };
          }
          const arg = translateExpr(a0, env, ctx);
          if (isListType(arg.type) && arg.type.elem === "Bool") {
            return { code: `(${arg.code}.${fnName} (fun (x : Bool) => x))`, type: "Bool" };
          }
          throw new TranslateError(`${fnName}() expects a generator expression or list[bool]`);
        }

        if (fnName === "sum" && (args.length === 1 || args.length === 2)) {
          const startCode = args.length === 2 ? coerceToExpected(translateExpr(args[1]!, env, ctx, "Int"), "Int").code : "(0 : Int)";
          const a0 = args[0]!;
          if (a0._type === "GeneratorExp") {
            const gens = asNodes(a0.generators);
            if (gens.length !== 1 || asNodes(gens[0]!.ifs).length > 1) {
              throw new TranslateError("unsupported generator expression inside sum()");
            }
            const gen = gens[0]!;
            const tgt = asNode(gen.target);
            if (!tgt || tgt._type !== "Name") throw new TranslateError("non-identifier target in sum()");
            const iter = translateExpr(asNode(gen.iter)!, env, ctx);
            if (!isListType(iter.type)) throw new TranslateError("sum() iterable must be list/range");
            const kName = String(tgt.id);
            const leanK = safeLeanIdent(kName);
            const innerEnv = new Map(env);
            innerEnv.set(kName, { leanCode: leanK, type: iter.type.elem });
            let srcList = iter.code;
            const ifs = asNodes(gen.ifs);
            if (ifs.length === 1) {
              const c = coerceToExpected(translateExpr(ifs[0]!, innerEnv, ctx, "Bool"), "Bool");
              srcList = `(${srcList}.filter (fun (${leanK} : ${leanTypeCode(iter.type.elem)}) => ${c.code}))`;
            }
            const elt = coerceToExpected(translateExpr(asNode(a0.elt)!, innerEnv, ctx, "Int"), "Int");
            return {
              code: `(List.foldl (fun (_acc : Int) (${leanK} : ${leanTypeCode(iter.type.elem)}) => _acc + ${elt.code}) ${startCode} ${srcList})`,
              type: "Int",
            };
          }
          const arg = translateExpr(a0, env, ctx);
          if (isListType(arg.type) && arg.type.elem === "Int") {
            return {
              code: `(List.foldl (fun (_acc : Int) (_x : Int) => _acc + _x) ${startCode} ${arg.code})`,
              type: "Int",
            };
          }
          throw new TranslateError("sum() expects list[int] or int generator");
        }

        if (fnName === "list" && args.length === 1) {
          const a0 = args[0]!;
          if (a0._type === "Call" && asNode(a0.func)?._type === "Name") {
            const innerFn = String(asNode(a0.func)!.id);
            const innerArgs = asNodes(a0.args);
            if (innerFn === "reversed" && innerArgs.length === 1) {
              const xs = translateExpr(innerArgs[0]!, env, ctx);
              if (isListType(xs.type)) return { code: `(${xs.code}.reverse)`, type: xs.type };
            }
            if (innerFn === "range") return translateRangeCall(innerArgs, env, ctx);
          }
          const arg = translateExpr(a0, env, ctx);
          if (isListType(arg.type)) return arg;
          throw new TranslateError(`list() unsupported on ${leanTypeCode(arg.type)}`);
        }

        // Local callable parameter `f(x)`
        const localEntry = env.get(fnName);
        if (localEntry && isFunType(localEntry.type) && args.length === 1) {
          const a0 = coerceToExpected(translateExpr(args[0]!, env, ctx, localEntry.type.dom), localEntry.type.dom);
          return { code: `(${localEntry.leanCode} ${a0.code})`, type: localEntry.type.cod };
        }

        // Same-file helper function call
        const callee = ctx.fns.get(fnName);
        if (callee) {
          if (args.length !== callee.params.length) {
            throw new TranslateError(`call to '${fnName}' expects ${callee.params.length} args, got ${args.length}`);
          }
          ctx.usedFns.add(fnName);
          const translatedArgs = args.map((a, i) => coerceToExpected(translateExpr(a, env, ctx, callee.params[i]!.type), callee.params[i]!.type));
          const calleeLean = `${ctx.prefix}${safeLeanIdent(fnName)}`;
          const callCode = translatedArgs.length > 0 ? `(${calleeLean} ${translatedArgs.map((a) => a.code).join(" ")})` : calleeLean;
          const retType = callee.hasRaise && ctx.enableExceptions ? exceptType(callee.returnType) : callee.returnType;
          return { code: callCode, type: retType };
        }

        throw new TranslateError(`unsupported Python function call '${fnName}(...)'`);
      }

      if (func._type === "Attribute") {
        const attr = String(func.attr);
        const recv = translateExpr(asNode(func.value)!, env, ctx);
        if (recv.type === "String") {
          if (attr === "startswith" && args.length === 1) {
            const p = coerceToExpected(translateExpr(args[0]!, env, ctx, "String"), "String");
            return { code: `(${recv.code}.startsWith ${p.code})`, type: "Bool" };
          }
          if (attr === "endswith" && args.length === 1) {
            const p = coerceToExpected(translateExpr(args[0]!, env, ctx, "String"), "String");
            return { code: `(${recv.code}.endsWith ${p.code})`, type: "Bool" };
          }
          if (attr === "split" && args.length === 1) {
            const sep = coerceToExpected(translateExpr(args[0]!, env, ctx, "String"), "String");
            return { code: `(tsStringSplit ${recv.code} ${sep.code})`, type: listType("String") };
          }
          if (attr === "join" && args.length === 1) {
            const xs = coerceToExpected(translateExpr(args[0]!, env, ctx, listType("String")), listType("String"));
            return { code: `(tsIntercalate ${recv.code} ${xs.code})`, type: "String" };
          }
          if (attr === "find" && args.length === 1) {
            const sub = coerceToExpected(translateExpr(args[0]!, env, ctx, "String"), "String");
            return { code: `(tsStringIndexOf ${recv.code} ${sub.code} 0)`, type: "Int" };
          }
        }
        if (isListType(recv.type) && isProdType(recv.type.elem)) {
          const kType = recv.type.elem.fst;
          const vType = recv.type.elem.snd;
          if (attr === "get" && (args.length === 1 || args.length === 2)) {
            const k = coerceToExpected(translateExpr(args[0]!, env, ctx, kType), kType);
            if (args.length === 1) {
              return { code: `(tsMapGet ${recv.code} ${k.code})`, type: optionType(vType) };
            }
            const dflt = coerceToExpected(translateExpr(args[1]!, env, ctx, vType), vType);
            return { code: `((tsMapGet ${recv.code} ${k.code}).getD ${dflt.code})`, type: vType };
          }
          if (attr === "keys" && args.length === 0) {
            return { code: `(${recv.code}.map Prod.fst)`, type: listType(kType) };
          }
          if (attr === "values" && args.length === 0) {
            return { code: `(${recv.code}.map Prod.snd)`, type: listType(vType) };
          }
        }
        throw new TranslateError(`unsupported Python method '.${attr}()' on ${leanTypeCode(recv.type)}`);
      }

      throw new TranslateError(`unsupported call target '${func._type}'`);
    }

    default:
      throw new TranslateError(`unsupported Python expression '${node._type}'`);
  }
}

function collectMutatedVars(stmts: PyAstNode[], out: Set<string>): void {
  for (const s of stmts) {
    switch (s._type) {
      case "Assign":
        for (const t of asNodes(s.targets)) {
          if (t._type === "Name") out.add(String(t.id));
          else if (t._type === "Tuple") {
            for (const e of asNodes(t.elts)) if (e._type === "Name") out.add(String(e.id));
          }
        }
        break;
      case "AnnAssign": {
        const t = asNode(s.target);
        if (t?._type === "Name") out.add(String(t.id));
        break;
      }
      case "AugAssign": {
        const t = asNode(s.target);
        if (t?._type === "Name") out.add(String(t.id));
        break;
      }
      case "Expr": {
        const v = asNode(s.value);
        if (v?._type === "Call" && asNode(v.func)?._type === "Attribute") {
          const fn = asNode(v.func)!;
          if (fn.attr === "append" && asNode(fn.value)?._type === "Name") {
            out.add(String(asNode(fn.value)!.id));
          }
        }
        break;
      }
      case "If":
        collectMutatedVars(asNodes(s.body), out);
        collectMutatedVars(asNodes(s.orelse), out);
        break;
      case "For":
        collectMutatedVars(asNodes(s.body), out);
        break;
    }
  }
}

function stmtsContainNodeType(stmts: PyAstNode[], kind: string): boolean {
  for (const s of stmts) {
    if (s._type === kind) return true;
    if (s._type === "If") {
      if (stmtsContainNodeType(asNodes(s.body), kind) || stmtsContainNodeType(asNodes(s.orelse), kind)) return true;
    } else if (s._type === "For" && kind === "Return") {
      if (stmtsContainNodeType(asNodes(s.body), kind)) return true;
    }
  }
  return false;
}

/** Detect `x is None` or `x is not None` for Option narrowing in `if` branches. */
function detectOptionNarrowing(test: PyAstNode, env: Map<string, EnvEntry>): { varName: string; isSomeInThen: boolean; elemType: LeanType } | null {
  if (test._type !== "Compare") return null;
  const ops = asNodes(test.ops);
  const comps = asNodes(test.comparators);
  if (ops.length !== 1 || comps.length !== 1) return null;
  const op = ops[0]!._type;
  if (op !== "Is" && op !== "IsNot" && op !== "Eq" && op !== "NotEq") return null;
  const left = asNode(test.left);
  const right = comps[0]!;
  const isNone = (n: PyAstNode | null) => Boolean(n && ((n._type === "Constant" && n.value === null) || (n._type === "Name" && n.id === "None")));
  let nameNode: PyAstNode | null = null;
  if (left?._type === "Name" && isNone(right)) nameNode = left;
  else if (right._type === "Name" && isNone(left)) nameNode = right;
  if (!nameNode) return null;
  const varName = String(nameNode.id);
  const entry = env.get(varName);
  if (!entry || !isOptionType(entry.type)) return null;
  const isSomeInThen = op === "IsNot" || op === "NotEq";
  return { varName, isSomeInThen, elemType: entry.type.elem };
}

function translateStmtBlock(
  stmts: PyAstNode[],
  idx: number,
  env: Map<string, EnvEntry>,
  retType: LeanType,
  ctx: TranslateCtx,
  onFallthrough: (endEnv: Map<string, EnvEntry>) => string,
): string {
  // Skip pass and docstrings
  while (idx < stmts.length && (stmts[idx]!._type === "Pass" || isDocstringStmt(stmts[idx]!))) {
    idx += 1;
  }
  if (idx >= stmts.length) return onFallthrough(env);

  const stmt = stmts[idx]!;
  const rest = stmts.slice(idx + 1);

  switch (stmt._type) {
    case "Return": {
      const valNode = asNode(stmt.value);
      if (!valNode) {
        if (retType === "Unit") return "()";
        if (isExceptType(retType) && retType.elem === "Unit") return `(Except.ok () : ${leanTypeCode(retType)})`;
        if (isOptionType(retType)) return `(none : ${leanTypeCode(retType)})`;
        throw new TranslateError(`bare 'return' in function returning ${leanTypeCode(retType)}`);
      }
      const valExpected = isExceptType(retType) ? retType.elem : retType;
      const expr = coerceToExpected(translateExpr(valNode, env, ctx, valExpected), valExpected);
      if (isExceptType(retType)) return `(Except.ok ${expr.code} : ${leanTypeCode(retType)})`;
      return expr.code;
    }

    case "Raise": {
      if (!isExceptType(retType)) {
        throw new TranslateError("raise statement encountered without exception lifting enabled");
      }
      const exc = asNode(stmt.exc);
      let excName = "Exception";
      let msgCode = '""';
      if (exc?._type === "Call") {
        const fn = asNode(exc.func);
        if (fn?._type === "Name") excName = String(fn.id);
        const args = asNodes(exc.args);
        if (args.length >= 1) {
          const a0 = args[0]!;
          if (a0._type === "Constant" && typeof a0.value === "string") msgCode = JSON.stringify(a0.value);
          else {
            const msgExpr = translateExpr(a0, env, ctx, "String");
            if (msgExpr.type === "String") msgCode = msgExpr.code;
          }
        }
      } else if (exc?._type === "Name") {
        excName = String(exc.id);
      }
      return `(Except.error (TsErr.errObj ${JSON.stringify(excName)} ${msgCode}) : ${leanTypeCode(retType)})`;
    }

    case "Assign": {
      const targets = asNodes(stmt.targets);
      if (targets.length !== 1) throw new TranslateError("chained assignment `a = b = c` is not supported");
      const tgt = targets[0]!;
      const rhsNode = asNode(stmt.value)!;
      if (tgt._type === "Name") {
        const name = String(tgt.id);
        const existing = env.get(name);
        const val = translateExpr(rhsNode, env, ctx, existing?.type);
        const vLean = freshVar(ctx, safeLeanIdent(name));
        const nextEnv = new Map(env);
        nextEnv.set(name, { leanCode: vLean, type: val.type });
        const cont = translateStmtBlock(stmts, idx + 1, nextEnv, retType, ctx, onFallthrough);
        return `(let ${vLean} : ${leanTypeCode(val.type)} := ${val.code}; ${cont})`;
      }
      if (tgt._type === "Tuple") {
        const elts = asNodes(tgt.elts);
        if (!elts.every((e) => e._type === "Name")) throw new TranslateError("nested tuple unpacking is not supported");
        const rhs = translateExpr(rhsNode, env, ctx);
        const flatTypes: LeanType[] = [];
        let cur: LeanType = rhs.type;
        for (let i = 0; i < elts.length - 1; i += 1) {
          if (!isProdType(cur)) throw new TranslateError("tuple unpacking arity mismatch");
          flatTypes.push(cur.fst);
          cur = cur.snd;
        }
        flatTypes.push(cur);
        const tmp = freshVar(ctx, "tup");
        const nextEnv = new Map(env);
        const lets: string[] = [`let ${tmp} : ${leanTypeCode(rhs.type)} := ${rhs.code}`];
        for (let i = 0; i < elts.length; i += 1) {
          const name = String(elts[i]!.id);
          const vLean = freshVar(ctx, safeLeanIdent(name));
          nextEnv.set(name, { leanCode: vLean, type: flatTypes[i]! });
          lets.push(`let ${vLean} : ${leanTypeCode(flatTypes[i]!)} := ${tupleProjCode(tmp, i, elts.length)}`);
        }
        const cont = translateStmtBlock(stmts, idx + 1, nextEnv, retType, ctx, onFallthrough);
        return `(${lets.join("; ")}; ${cont})`;
      }
      throw new TranslateError(`unsupported assignment target '${tgt._type}'`);
    }

    case "AnnAssign": {
      const tgt = asNode(stmt.target);
      const valNode = asNode(stmt.value);
      if (!tgt || tgt._type !== "Name" || !valNode) {
        throw new TranslateError("only simple annotated assignments `x: T = expr` are supported");
      }
      const annType = parsePyTypeAnnotation(asNode(stmt.annotation));
      const val = coerceToExpected(translateExpr(valNode, env, ctx, annType), annType);
      const name = String(tgt.id);
      const vLean = freshVar(ctx, safeLeanIdent(name));
      const nextEnv = new Map(env);
      nextEnv.set(name, { leanCode: vLean, type: annType });
      const cont = translateStmtBlock(stmts, idx + 1, nextEnv, retType, ctx, onFallthrough);
      return `(let ${vLean} : ${leanTypeCode(annType)} := ${val.code}; ${cont})`;
    }

    case "AugAssign": {
      const tgt = asNode(stmt.target);
      if (!tgt || tgt._type !== "Name") throw new TranslateError("augmented assignment target must be a variable");
      const name = String(tgt.id);
      const cur = env.get(name);
      if (!cur) throw new TranslateError(`augmented assignment to unbound variable '${name}'`);
      const syntheticBin: PyAstNode = {
        _type: "BinOp",
        left: { _type: "Name", id: name },
        op: stmt.op,
        right: stmt.value,
      };
      const val = coerceToExpected(translateExpr(syntheticBin, env, ctx, cur.type), cur.type);
      const vLean = freshVar(ctx, safeLeanIdent(name));
      const nextEnv = new Map(env);
      nextEnv.set(name, { leanCode: vLean, type: cur.type });
      const cont = translateStmtBlock(stmts, idx + 1, nextEnv, retType, ctx, onFallthrough);
      return `(let ${vLean} : ${leanTypeCode(cur.type)} := ${val.code}; ${cont})`;
    }

    case "Expr": {
      const val = asNode(stmt.value);
      // Support local `xs.append(v)` mutation
      if (val?._type === "Call" && asNode(val.func)?._type === "Attribute") {
        const fn = asNode(val.func)!;
        const args = asNodes(val.args);
        if (fn.attr === "append" && args.length === 1 && asNode(fn.value)?._type === "Name") {
          const name = String(asNode(fn.value)!.id);
          const cur = env.get(name);
          if (cur && isListType(cur.type)) {
            const elem = coerceToExpected(translateExpr(args[0]!, env, ctx, cur.type.elem), cur.type.elem);
            const vLean = freshVar(ctx, safeLeanIdent(name));
            const nextEnv = new Map(env);
            nextEnv.set(name, { leanCode: vLean, type: cur.type });
            const cont = translateStmtBlock(stmts, idx + 1, nextEnv, retType, ctx, onFallthrough);
            return `(let ${vLean} : ${leanTypeCode(cur.type)} := ${cur.leanCode} ++ [${elem.code}]; ${cont})`;
          }
        }
      }
      throw new TranslateError(`unsupported expression statement '${val?._type ?? "unknown"}'`);
    }

    case "If": {
      const testNode = asNode(stmt.test)!;
      const thenBody = asNodes(stmt.body);
      const elseBody = asNodes(stmt.orelse);
      const narrowing = detectOptionNarrowing(testNode, env);

      const contFn = (branchEnv: Map<string, EnvEntry>) =>
        translateStmtBlock(stmts, idx + 1, branchEnv, retType, ctx, onFallthrough);

      if (narrowing) {
        const optEntry = env.get(narrowing.varName)!;
        const unwrapped = freshVar(ctx, safeLeanIdent(narrowing.varName));
        const someEnv = new Map(env);
        someEnv.set(narrowing.varName, { leanCode: unwrapped, type: narrowing.elemType });
        const someStmts = narrowing.isSomeInThen ? thenBody : elseBody;
        const noneStmts = narrowing.isSomeInThen ? elseBody : thenBody;
        const noneCode = translateStmtBlock(noneStmts, 0, env, retType, ctx, contFn);
        const someCode = translateStmtBlock(someStmts, 0, someEnv, retType, ctx, contFn);
        return `(match ${optEntry.leanCode} with | none => ${noneCode} | some ${unwrapped} => ${someCode})`;
      }

      const test = coerceToExpected(translateExpr(testNode, env, ctx, "Bool"), "Bool");
      const thenCode = translateStmtBlock(thenBody, 0, env, retType, ctx, contFn);
      const elseCode = translateStmtBlock(elseBody, 0, env, retType, ctx, contFn);
      return `(if ${test.code} = true then ${thenCode} else ${elseCode})`;
    }

    case "For": {
      if (asNodes(stmt.orelse).length > 0) {
        throw new TranslateError("for...else loops are not supported");
      }
      const target = asNode(stmt.target);
      if (!target || target._type !== "Name") {
        throw new TranslateError("for-loop target must be a simple identifier");
      }
      const iterExpr = translateExpr(asNode(stmt.iter)!, env, ctx);
      if (!isListType(iterExpr.type)) {
        throw new TranslateError(`for-loop iterable must be list/range, got ${leanTypeCode(iterExpr.type)}`);
      }
      const bodyStmts = asNodes(stmt.body);
      const loopVar = String(target.id);
      const leanLoopVar = safeLeanIdent(loopVar);

      const hasReturn = stmtsContainNodeType(bodyStmts, "Return");
      const hasBreak = stmtsContainNodeType(bodyStmts, "Break");
      const mutated = new Set<string>();
      collectMutatedVars(bodyStmts, mutated);
      const carriedNames = [...mutated].filter((v) => env.has(v)).sort();
      const carriedTypes = carriedNames.map((v) => env.get(v)!.type);

      if (hasReturn && hasBreak) {
        throw new TranslateError("for-loop combining both 'return' and 'break' is not supported");
      }

      if (hasReturn) {
        // State = Option RetType (when no other carried vars) OR (Option RetType × StateTuple)
        const optRetType = optionType(retType);
        const stateTypes = carriedTypes.length === 0 ? [optRetType] : [optRetType, ...carriedTypes];
        const stateType = tupleTypeOf(stateTypes);
        const accVar = freshVar(ctx, "acc");
        const initState = tupleCode([
          `(none : ${leanTypeCode(optRetType)})`,
          ...carriedNames.map((v) => env.get(v)!.leanCode),
        ]);

        const stepEnv = new Map(env);
        stepEnv.set(loopVar, { leanCode: leanLoopVar, type: iterExpr.type.elem });
        for (let i = 0; i < carriedNames.length; i += 1) {
          stepEnv.set(carriedNames[i]!, {
            leanCode: tupleProjCode(accVar, i + 1, stateTypes.length),
            type: carriedTypes[i]!,
          });
        }

        const translateLoopBody = (
          bStmts: PyAstNode[],
          bIdx: number,
          bEnv: Map<string, EnvEntry>,
          onDone: (e: Map<string, EnvEntry>) => string,
        ): string => {
          while (bIdx < bStmts.length && (bStmts[bIdx]!._type === "Pass" || isDocstringStmt(bStmts[bIdx]!))) {
            bIdx += 1;
          }
          if (bIdx >= bStmts.length) return onDone(bEnv);
          const bs = bStmts[bIdx]!;
          if (bs._type === "Continue") return onDone(bEnv);
          if (bs._type === "Return") {
            const valNode = asNode(bs.value);
            const valExp = isExceptType(retType) ? retType.elem : retType;
            const expr = valNode
              ? coerceToExpected(translateExpr(valNode, bEnv, ctx, valExp), valExp)
              : { code: "()", type: "Unit" as LeanType };
            const retVal = isExceptType(retType) ? `(Except.ok ${expr.code} : ${leanTypeCode(retType)})` : expr.code;
            return tupleCode([`(some ${retVal})`, ...carriedNames.map((v) => bEnv.get(v)!.leanCode)]);
          }
          if (bs._type === "If") {
            const test = coerceToExpected(translateExpr(asNode(bs.test)!, bEnv, ctx, "Bool"), "Bool");
            const nextCont = (e: Map<string, EnvEntry>) => translateLoopBody(bStmts, bIdx + 1, e, onDone);
            const th = translateLoopBody(asNodes(bs.body), 0, bEnv, nextCont);
            const el = translateLoopBody(asNodes(bs.orelse), 0, bEnv, nextCont);
            return `(if ${test.code} = true then ${th} else ${el})`;
          }
          if (bs._type === "Assign" || bs._type === "AugAssign" || bs._type === "Expr") {
            // Reuse statement lowering with custom continuation
            return translateStmtBlock([bs], 0, bEnv, stateType, ctx, (e2) => translateLoopBody(bStmts, bIdx + 1, e2, onDone));
          }
          throw new TranslateError(`unsupported statement '${bs._type}' inside early-return for-loop`);
        };

        const bodyNext = (endEnv: Map<string, EnvEntry>) =>
          tupleCode([`(none : ${leanTypeCode(optRetType)})`, ...carriedNames.map((v) => endEnv.get(v)!.leanCode)]);
        const stepCore = translateLoopBody(bodyStmts, 0, stepEnv, bodyNext);
        const earlyProj = tupleProjCode(accVar, 0, stateTypes.length);
        const foldRes = freshVar(ctx, "loop");
        const foldCode =
          `(List.foldl (fun (${accVar} : ${leanTypeCode(stateType)}) (${leanLoopVar} : ${leanTypeCode(iterExpr.type.elem)}) => ` +
          `match ${earlyProj} with | some _ => ${accVar} | none => ${stepCore}) ${initState} ${iterExpr.code})`;

        const afterEnv = new Map(env);
        for (let i = 0; i < carriedNames.length; i += 1) {
          afterEnv.set(carriedNames[i]!, {
            leanCode: tupleProjCode(foldRes, i + 1, stateTypes.length),
            type: carriedTypes[i]!,
          });
        }
        const afterEarlyProj = tupleProjCode(foldRes, 0, stateTypes.length);
        const retBind = freshVar(ctx, "ret");
        const restCode = translateStmtBlock(stmts, idx + 1, afterEnv, retType, ctx, onFallthrough);
        return `(let ${foldRes} : ${leanTypeCode(stateType)} := ${foldCode}; match ${afterEarlyProj} with | some ${retBind} => ${retBind} | none => ${restCode})`;
      }

      if (hasBreak) {
        const stateTypes: LeanType[] = ["Bool", ...carriedTypes];
        const stateType = tupleTypeOf(stateTypes);
        const accVar = freshVar(ctx, "acc");
        const initState = tupleCode(["false", ...carriedNames.map((v) => env.get(v)!.leanCode)]);
        const stepEnv = new Map(env);
        stepEnv.set(loopVar, { leanCode: leanLoopVar, type: iterExpr.type.elem });
        for (let i = 0; i < carriedNames.length; i += 1) {
          stepEnv.set(carriedNames[i]!, {
            leanCode: tupleProjCode(accVar, i + 1, stateTypes.length),
            type: carriedTypes[i]!,
          });
        }

        const translateBreakBody = (
          bStmts: PyAstNode[],
          bIdx: number,
          bEnv: Map<string, EnvEntry>,
          onDone: (e: Map<string, EnvEntry>) => string,
        ): string => {
          while (bIdx < bStmts.length && (bStmts[bIdx]!._type === "Pass" || isDocstringStmt(bStmts[bIdx]!))) {
            bIdx += 1;
          }
          if (bIdx >= bStmts.length) return onDone(bEnv);
          const bs = bStmts[bIdx]!;
          if (bs._type === "Continue") return onDone(bEnv);
          if (bs._type === "Break") {
            return tupleCode(["true", ...carriedNames.map((v) => bEnv.get(v)!.leanCode)]);
          }
          if (bs._type === "If") {
            const test = coerceToExpected(translateExpr(asNode(bs.test)!, bEnv, ctx, "Bool"), "Bool");
            const nextCont = (e: Map<string, EnvEntry>) => translateBreakBody(bStmts, bIdx + 1, e, onDone);
            const th = translateBreakBody(asNodes(bs.body), 0, bEnv, nextCont);
            const el = translateBreakBody(asNodes(bs.orelse), 0, bEnv, nextCont);
            return `(if ${test.code} = true then ${th} else ${el})`;
          }
          if (bs._type === "Assign" || bs._type === "AugAssign" || bs._type === "Expr") {
            return translateStmtBlock([bs], 0, bEnv, stateType, ctx, (e2) => translateBreakBody(bStmts, bIdx + 1, e2, onDone));
          }
          throw new TranslateError(`unsupported statement '${bs._type}' inside break for-loop`);
        };

        const bodyNext = (endEnv: Map<string, EnvEntry>) =>
          tupleCode(["false", ...carriedNames.map((v) => endEnv.get(v)!.leanCode)]);
        const stepCore = translateBreakBody(bodyStmts, 0, stepEnv, bodyNext);
        const brkProj = tupleProjCode(accVar, 0, stateTypes.length);
        const foldRes = freshVar(ctx, "loop");
        const foldCode =
          `(List.foldl (fun (${accVar} : ${leanTypeCode(stateType)}) (${leanLoopVar} : ${leanTypeCode(iterExpr.type.elem)}) => ` +
          `if ${brkProj} = true then ${accVar} else ${stepCore}) ${initState} ${iterExpr.code})`;

        const afterEnv = new Map(env);
        for (let i = 0; i < carriedNames.length; i += 1) {
          afterEnv.set(carriedNames[i]!, {
            leanCode: tupleProjCode(foldRes, i + 1, stateTypes.length),
            type: carriedTypes[i]!,
          });
        }
        const restCode = translateStmtBlock(stmts, idx + 1, afterEnv, retType, ctx, onFallthrough);
        return `(let ${foldRes} : ${leanTypeCode(stateType)} := ${foldCode}; ${restCode})`;
      }

      // Pure accumulating for-loop (no break, no return) -> direct List.foldl matching proof.ts LOOP_LEMMAS!
      const stateType = tupleTypeOf(carriedTypes);
      const accVar = freshVar(ctx, "acc");
      const initState = tupleCode(carriedNames.map((v) => env.get(v)!.leanCode));
      const stepEnv = new Map(env);
      stepEnv.set(loopVar, { leanCode: leanLoopVar, type: iterExpr.type.elem });
      for (let i = 0; i < carriedNames.length; i += 1) {
        stepEnv.set(carriedNames[i]!, {
          leanCode: tupleProjCode(accVar, i, carriedNames.length),
          type: carriedTypes[i]!,
        });
      }

      const translatePureBody = (
        bStmts: PyAstNode[],
        bIdx: number,
        bEnv: Map<string, EnvEntry>,
        onDone: (e: Map<string, EnvEntry>) => string,
      ): string => {
        while (bIdx < bStmts.length && (bStmts[bIdx]!._type === "Pass" || isDocstringStmt(bStmts[bIdx]!))) {
          bIdx += 1;
        }
        if (bIdx >= bStmts.length) return onDone(bEnv);
        const bs = bStmts[bIdx]!;
        if (bs._type === "Continue") return onDone(bEnv);
        if (bs._type === "If") {
          const test = coerceToExpected(translateExpr(asNode(bs.test)!, bEnv, ctx, "Bool"), "Bool");
          const nextCont = (e: Map<string, EnvEntry>) => translatePureBody(bStmts, bIdx + 1, e, onDone);
          const th = translatePureBody(asNodes(bs.body), 0, bEnv, nextCont);
          const el = translatePureBody(asNodes(bs.orelse), 0, bEnv, nextCont);
          return `(if ${test.code} = true then ${th} else ${el})`;
        }
        if (bs._type === "Assign" || bs._type === "AnnAssign" || bs._type === "AugAssign" || bs._type === "Expr") {
          return translateStmtBlock([bs], 0, bEnv, stateType, ctx, (e2) => translatePureBody(bStmts, bIdx + 1, e2, onDone));
        }
        throw new TranslateError(`unsupported statement '${bs._type}' inside for-loop`);
      };

      const stepCore = translatePureBody(bodyStmts, 0, stepEnv, (e) => tupleCode(carriedNames.map((v) => e.get(v)!.leanCode)));
      const foldRes = freshVar(ctx, "loop");
      const foldCode =
        `(List.foldl (fun (${accVar} : ${leanTypeCode(stateType)}) (${leanLoopVar} : ${leanTypeCode(iterExpr.type.elem)}) => ` +
        `${stepCore}) ${initState} ${iterExpr.code})`;

      const afterEnv = new Map(env);
      for (let i = 0; i < carriedNames.length; i += 1) {
        afterEnv.set(carriedNames[i]!, {
          leanCode: tupleProjCode(foldRes, i, carriedNames.length),
          type: carriedTypes[i]!,
        });
      }
      const restCode = translateStmtBlock(stmts, idx + 1, afterEnv, retType, ctx, onFallthrough);
      return `(let ${foldRes} : ${leanTypeCode(stateType)} := ${foldCode}; ${restCode})`;
    }

    default:
      throw new TranslateError(`unsupported Python statement '${stmt._type}'`);
  }
}

export interface TranslatePythonOptions {
  enableExceptions?: boolean;
}

export function translatePythonSource(
  source: string,
  fileName: string,
  prefix: string,
  entry: string,
  opts: TranslatePythonOptions = {},
): TranslatedUnit {
  let mod: PyAstNode;
  try {
    mod = parsePythonAst(source);
  } catch (err) {
    throw new TranslateError(`failed to parse Python file '${fileName}': ${err instanceof Error ? err.message : String(err)}`);
  }

  const fns = new Map<string, PyFnDecl>();
  const consts = new Map<string, PyConstEntry>();

  const registerFunction = (fnNode: PyAstNode, fullName: string, skipSelf: boolean): void => {
    const argsNode = asNode(fnNode.args);
    if (!argsNode) throw new TranslateError(`malformed function '${fullName}'`);
    if (asNode(argsNode.vararg) || asNode(argsNode.kwarg) || asNodes(argsNode.kwonlyargs).length > 0) {
      if (fullName === entry) {
        throw new TranslateError(`*args/**kwargs/kw-only parameters in '${fullName}' are not yet supported`);
      }
      return;
    }
    const rawArgs = [...asNodes(argsNode.posonlyargs), ...asNodes(argsNode.args)];
    const startIdx = skipSelf && rawArgs.length > 0 && rawArgs[0]!.arg === "self" ? 1 : 0;
    const params: Array<{ name: string; type: LeanType }> = [];
    for (let i = startIdx; i < rawArgs.length; i += 1) {
      const arg = rawArgs[i]!;
      const ann = asNode(arg.annotation);
      if (!ann) {
        if (fullName === entry) {
          throw new TranslateError(`parameter '${String(arg.arg)}' of '${fullName}' is missing a Python type annotation`);
        }
        return;
      }
      params.push({ name: String(arg.arg), type: parsePyTypeAnnotation(ann) });
    }
    const retAnn = asNode(fnNode.returns);
    if (!retAnn) {
      if (fullName === entry) {
        throw new TranslateError(`function '${fullName}' is missing a return type annotation`);
      }
      return;
    }
    const returnType = parsePyTypeAnnotation(retAnn);
    const body = asNodes(fnNode.body);
    fns.set(fullName, {
      name: fullName,
      params,
      returnType,
      body,
      hasRaise: astContainsRaise(body),
    });
  };

  // First pass: collect top-level functions, class methods, and pure literal constants
  for (const stmt of asNodes(mod.body)) {
    if (stmt._type === "FunctionDef" && typeof stmt.name === "string") {
      try {
        registerFunction(stmt, stmt.name, false);
      } catch (e) {
        if (stmt.name === entry) throw e;
      }
    } else if (stmt._type === "ClassDef" && typeof stmt.name === "string") {
      for (const m of asNodes(stmt.body)) {
        if (m._type === "FunctionDef" && typeof m.name === "string") {
          const dotName = `${stmt.name}.${m.name}`;
          const dunderName = `${stmt.name}__${m.name}`;
          const isTarget = entry === dotName || entry === dunderName;
          const decs = asNodes(m.decorator_list);
          const isStatic = decs.some((d) => d._type === "Name" && d.id === "staticmethod");
          try {
            registerFunction(m, isTarget ? entry : dotName, !isStatic);
          } catch (e) {
            if (isTarget) throw e;
          }
        }
      }
    } else if (stmt._type === "Assign" || stmt._type === "AnnAssign") {
      const tgt = stmt._type === "Assign" ? asNodes(stmt.targets)[0] : asNode(stmt.target);
      const valNode = asNode(stmt.value);
      if (tgt?._type === "Name" && valNode) {
        const name = String(tgt.id);
        const dummyCtx: TranslateCtx = {
          prefix,
          fns: new Map(),
          consts,
          usedFns: new Set(),
          usedConsts: new Set(),
          enableExceptions: false,
          freshCounter: 0,
        };
        try {
          const annType = stmt._type === "AnnAssign" && asNode(stmt.annotation) ? parsePyTypeAnnotation(asNode(stmt.annotation)) : undefined;
          const translated = translateExpr(valNode, new Map(), dummyCtx, annType);
          const leanName = `${prefix}${safeLeanIdent(name)}`;
          consts.set(name, { name, leanName, type: translated.type, code: translated.code });
        } catch {
          // Ignore non-translatable top-level constants unless referenced
        }
      }
    }
  }

  const entryDecl = fns.get(entry);
  if (!entryDecl) {
    const defined = [...fns.keys()];
    throw new TranslateError(`function '${entry}' not found (defined: ${defined.join(", ") || "none"})`);
  }

  const ctx: TranslateCtx = {
    prefix,
    fns,
    consts,
    usedFns: new Set(),
    usedConsts: new Set(),
    enableExceptions: Boolean(opts.enableExceptions || entryDecl.hasRaise),
    freshCounter: 0,
  };

  // Emit entry and transitively called helpers in callee-first order
  const emittedFns = new Map<string, { meta: FnMeta; defCode: string }>();
  const visiting = new Set<string>();
  const order: string[] = [];

  const compileFn = (fnName: string): void => {
    if (emittedFns.has(fnName)) return;
    if (visiting.has(fnName)) throw new TranslateError(`recursive Python function '${fnName}' is not yet supported`);
    visiting.add(fnName);
    const decl = fns.get(fnName)!;
    const prevUsed = new Set(ctx.usedFns);

    const env = new Map<string, EnvEntry>();
    const paramMetas: ParamMeta[] = decl.params.map((p) => {
      const leanName = safeLeanIdent(p.name);
      env.set(p.name, { leanCode: leanName, type: p.type });
      return { tsName: p.name, leanName, type: p.type };
    });

    const effectiveRetType = decl.hasRaise && ctx.enableExceptions ? exceptType(decl.returnType) : decl.returnType;
    const bodyCode = translateStmtBlock(decl.body, 0, env, effectiveRetType, ctx, () => {
      if (effectiveRetType === "Unit") return "()";
      if (isExceptType(effectiveRetType) && effectiveRetType.elem === "Unit") {
        return `(Except.ok () : ${leanTypeCode(effectiveRetType)})`;
      }
      if (isOptionType(effectiveRetType)) return `(none : ${leanTypeCode(effectiveRetType)})`;
      return defaultValCode(effectiveRetType);
    });

    // Compile any newly discovered callees first
    for (const callee of ctx.usedFns) {
      if (!prevUsed.has(callee) && callee !== fnName) compileFn(callee);
    }

    const leanName = `${prefix}${safeLeanIdent(fnName)}`;
    const binders = paramMetas.map((p) => `(${p.leanName} : ${leanTypeCode(p.type)})`).join(" ");
    const defCode = binders
      ? `def ${leanName} ${binders} : ${leanTypeCode(effectiveRetType)} :=\n  ${bodyCode}`
      : `def ${leanName} : ${leanTypeCode(effectiveRetType)} :=\n  ${bodyCode}`;

    emittedFns.set(fnName, {
      meta: {
        tsName: fnName,
        leanName,
        params: paramMetas,
        returnType: effectiveRetType,
      },
      defCode,
    });
    order.push(fnName);
    visiting.delete(fnName);
  };

  compileFn(entry);

  const constDefs: string[] = [];
  const emittedConsts: string[] = [];
  for (const cName of ctx.usedConsts) {
    const c = consts.get(cName);
    if (!c) continue;
    emittedConsts.push(c.leanName);
    constDefs.push(`def ${c.leanName} : ${leanTypeCode(c.type)} := ${c.code}`);
  }

  const fnMetas = order.map((n) => emittedFns.get(n)!.meta);
  const fnDefs = order.map((n) => emittedFns.get(n)!.defCode);

  return {
    prefix,
    functions: fnMetas,
    consts: emittedConsts,
    entry: emittedFns.get(entry)!.meta,
    defsCode: [...constDefs, ...fnDefs].join("\n\n"),
  };
}
