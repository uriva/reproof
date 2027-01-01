// Lean type representation shared by the translator, the library-inference
// engine, and the counterexample search.

export interface RecordField {
  name: string;
  type: LeanType;
  /** When `type` is `Option T`, records whether `none` represents strictly `undefined`
   *  (`a?: T` / `a: T | undefined`) or strictly `null` (`a: T | null`). */
  nullability?: "undef" | "null";
}

export interface TaggedBranch {
  /** Canonical literal tag string ("false"/"true" for Bool; raw string for String). */
  tagKey: string;
  /** Lean literal expression for the tag ("false"/"true" or JSON string literal). */
  tagCode: string;
  /** Payload fields (excluding the discriminant tag field). */
  payload: RecordLeanType;
}

export type TypeofTag = "boolean" | "number" | "object" | "string";

export interface TypeofBranch {
  tag: TypeofTag;
  type: LeanType;
}

export type LeanType =
  | "Int"
  | "Bool"
  | "String"
  | "Unit"
  | "TsErr"
  | "TsError"
  | "TsRegExpMatch"
  | "TsStatelessRegex"
  | { kind: "prod"; fst: LeanType; snd: LeanType; arity?: number }
  | { kind: "fun"; dom: LeanType; cod: LeanType }
  | { kind: "list"; elem: LeanType }
  | { kind: "jsSet"; elem: LeanType }
  | { kind: "option"; elem: LeanType }
  | { kind: "nullish"; elem: LeanType }
  | { kind: "async"; elem: LeanType }
  | { kind: "except"; elem: LeanType }
  | { kind: "outcome"; state: LeanType; ret: LeanType }
  | { kind: "tryExcept"; state: LeanType; ok: LeanType }
  | { kind: "never" }
  | { kind: "record"; fields: RecordField[] }
  | { kind: "taggedUnion"; tagField: string; tagType: "Bool" | "String"; branches: TaggedBranch[] }
  | { kind: "typeofUnion"; branches: TypeofBranch[] }
  | { kind: "opaque"; name: string }
  | { kind: "charcode" };

export type ProdLeanType = Extract<LeanType, { kind: "prod" }>;
export type FunLeanType = Extract<LeanType, { kind: "fun" }>;
export type ListLeanType = Extract<LeanType, { kind: "list" }>;
export type JsSetLeanType = Extract<LeanType, { kind: "jsSet" }>;
export type OptionLeanType = Extract<LeanType, { kind: "option" }>;
export type NullishLeanType = Extract<LeanType, { kind: "nullish" }>;
export type AsyncLeanType = Extract<LeanType, { kind: "async" }>;
export type ExceptLeanType = Extract<LeanType, { kind: "except" }>;
export type OutcomeLeanType = Extract<LeanType, { kind: "outcome" }>;
export type TryExceptLeanType = Extract<LeanType, { kind: "tryExcept" }>;
export type NeverLeanType = Extract<LeanType, { kind: "never" }>;
export type RecordLeanType = Extract<LeanType, { kind: "record" }>;
export type TaggedUnionLeanType = Extract<LeanType, { kind: "taggedUnion" }>;
export type TypeofUnionLeanType = Extract<LeanType, { kind: "typeofUnion" }>;
export type OpaqueLeanType = Extract<LeanType, { kind: "opaque" }>;

export function leanTypeCode(t: LeanType): string {
  if (typeof t === "string") {
    if (t === "TsError") return "(String × String × String)";
    if (t === "TsRegExpMatch") return "((List (Option String)) × ((Option Int) × (Option String)))";
    if (t === "TsStatelessRegex") return "(String → Bool)";
    return t;
  }
  switch (t.kind) {
    case "prod":
      return `(${leanTypeCode(t.fst)} × ${leanTypeCode(t.snd)})`;
    case "fun":
      return `(${leanTypeCode(t.dom)} → ${leanTypeCode(t.cod)})`;
    case "list":
      return `(List ${leanTypeCode(t.elem)})`;
    case "jsSet":
      return `(List ${leanTypeCode(t.elem)})`;
    case "option":
      return `(Option ${leanTypeCode(t.elem)})`;
    case "nullish":
      return `(TsNullish ${leanTypeCode(t.elem)})`;
    case "async":
      return `(TsAsync ${leanTypeCode(t.elem)})`;
    case "except":
      return `(Except TsErr ${leanTypeCode(t.elem)})`;
    case "outcome":
      return `(TsOutcome ${leanTypeCode(t.state)} ${leanTypeCode(t.ret)})`;
    case "tryExcept":
      return `(Except (${leanTypeCode(t.state)} × TsErr) ${leanTypeCode(t.ok)})`;
    case "never":
      return "Empty";
    case "record": {
      if (t.fields.length === 0) return "Unit";
      let code = leanTypeCode(t.fields[t.fields.length - 1]!.type);
      for (let i = t.fields.length - 2; i >= 0; i--) {
        code = `(${leanTypeCode(t.fields[i]!.type)} × ${code})`;
      }
      return code;
    }
    case "taggedUnion": {
      let code = leanTypeCode(t.branches[t.branches.length - 1]!.payload);
      for (let i = t.branches.length - 2; i >= 0; i--) {
        code = `(${leanTypeCode(t.branches[i]!.payload)} ⊕ ${code})`;
      }
      return code;
    }
    case "typeofUnion": {
      let code = leanTypeCode(t.branches[t.branches.length - 1]!.type);
      for (let i = t.branches.length - 2; i >= 0; i--) {
        code = `(${leanTypeCode(t.branches[i]!.type)} ⊕ ${code})`;
      }
      return code;
    }
    case "opaque":
      return `TsOpaque_${t.name}`;
    case "charcode":
      return "(Option Int)";
  }
}

/** Structural key distinguishing records with different field names even if
 *  their underlying Lean tuple types coincide. */
export function typeKey(t: LeanType): string {
  if (typeof t === "string") return t;
  switch (t.kind) {
    case "prod": {
      const comps = flattenProd(t)!;
      return `prod(${comps.map(typeKey).join(",")})`;
    }
    case "fun":
      return `fun(${typeKey(t.dom)},${typeKey(t.cod)})`;
    case "list":
      return `list(${typeKey(t.elem)})`;
    case "jsSet":
      return `jsSet(${typeKey(t.elem)})`;
    case "option":
      return `option(${typeKey(t.elem)})`;
    case "nullish":
      return `nullish(${typeKey(t.elem)})`;
    case "async":
      return `async(${typeKey(t.elem)})`;
    case "except":
      return `except(${typeKey(t.elem)})`;
    case "outcome":
      return `outcome(${typeKey(t.state)},${typeKey(t.ret)})`;
    case "tryExcept":
      return `tryExcept(${typeKey(t.state)},${typeKey(t.ok)})`;
    case "never":
      return "never";
    case "record":
      return `record(${t.fields.map((f) => `${f.name}:${typeKey(f.type)}`).join(",")})`;
    case "taggedUnion":
      return `taggedUnion(${t.tagField}:${t.tagType};${t.branches.map((b) => `${b.tagKey}=${typeKey(b.payload)}`).join("|")})`;
    case "typeofUnion":
      return `typeofUnion(${t.branches.map((b) => `${b.tag}=${typeKey(b.type)}`).join("|")})`;
    case "opaque":
      return `opaque(${t.name})`;
    case "charcode":
      return "charcode";
  }
}

export function sameLeanType(a: LeanType, b: LeanType): boolean {
  return typeKey(a) === typeKey(b);
}

export const prodType = (fst: LeanType, snd: LeanType): LeanType => ({ kind: "prod", fst, snd });
/** Build a right-nested tuple type from >= 2 components, preserving exact arity
 *  so nested tuples like `[A, [B, C]]` (arity 2) stay distinct from flat tuples `[A, B, C]` (arity 3). */
export function tupleType(elems: readonly LeanType[]): ProdLeanType {
  if (elems.length < 2) throw new Error(`tupleType requires at least 2 elements (got ${elems.length})`);
  let t: ProdLeanType = { kind: "prod", fst: elems[elems.length - 2]!, snd: elems[elems.length - 1]! };
  for (let i = elems.length - 3; i >= 0; i--) {
    t = { kind: "prod", fst: elems[i]!, snd: t, arity: elems.length - i };
  }
  return t;
}
export const funType = (dom: LeanType, cod: LeanType): LeanType => ({ kind: "fun", dom, cod });
export const listType = (elem: LeanType): LeanType => ({ kind: "list", elem });
export const jsSetType = (elem: LeanType): JsSetLeanType => ({ kind: "jsSet", elem });
export const optionType = (elem: LeanType): LeanType => ({ kind: "option", elem });
export const nullishType = (elem: LeanType): NullishLeanType => ({ kind: "nullish", elem });
export const asyncType = (elem: LeanType): LeanType => ({ kind: "async", elem });
export const exceptType = (elem: LeanType): ExceptLeanType => ({ kind: "except", elem });
export const outcomeType = (state: LeanType, ret: LeanType): OutcomeLeanType => ({ kind: "outcome", state, ret });
export const tryExceptType = (state: LeanType, ok: LeanType): TryExceptLeanType => ({ kind: "tryExcept", state, ok });
export const neverType: NeverLeanType = { kind: "never" };
export const recordType = (fields: RecordField[]): RecordLeanType => ({
  kind: "record",
  fields: [...fields].sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0)),
});
export const taggedUnionType = (
  tagField: string,
  tagType: "Bool" | "String",
  branches: TaggedBranch[],
): TaggedUnionLeanType => ({
  kind: "taggedUnion",
  tagField,
  tagType,
  branches: [...branches].sort((a, b) => (a.tagKey < b.tagKey ? -1 : a.tagKey > b.tagKey ? 1 : 0)),
});
export const typeofUnionType = (branches: TypeofBranch[]): TypeofUnionLeanType => ({
  kind: "typeofUnion",
  branches: [...branches].sort((a, b) => (a.tag < b.tag ? -1 : a.tag > b.tag ? 1 : 0)),
});
export const opaqueType = (name: string): OpaqueLeanType => ({
  kind: "opaque",
  name: name.replace(/[^A-Za-z0-9_]/g, "_") || "Opaque",
});
export const charCodeType: LeanType = { kind: "charcode" };

export const isProdType = (t: LeanType): t is ProdLeanType => typeof t !== "string" && t.kind === "prod";
export const isFunType = (t: LeanType): t is FunLeanType => typeof t !== "string" && t.kind === "fun";
export const isListType = (t: LeanType): t is ListLeanType => typeof t !== "string" && t.kind === "list";
export const isJsSetType = (t: LeanType): t is JsSetLeanType => typeof t !== "string" && t.kind === "jsSet";
export const isOptionType = (t: LeanType): t is OptionLeanType => typeof t !== "string" && t.kind === "option";
export const isNullishType = (t: LeanType): t is NullishLeanType => typeof t !== "string" && t.kind === "nullish";
export const isAsyncType = (t: LeanType): t is AsyncLeanType => typeof t !== "string" && t.kind === "async";
export const isExceptType = (t: LeanType): t is ExceptLeanType => typeof t !== "string" && t.kind === "except";
export const isOutcomeType = (t: LeanType): t is OutcomeLeanType => typeof t !== "string" && t.kind === "outcome";
export const isTryExceptType = (t: LeanType): t is TryExceptLeanType => typeof t !== "string" && t.kind === "tryExcept";
export const isNeverType = (t: LeanType): t is NeverLeanType => typeof t !== "string" && t.kind === "never";
export const isRecordType = (t: LeanType): t is RecordLeanType => typeof t !== "string" && t.kind === "record";
export const isTaggedUnionType = (t: LeanType): t is TaggedUnionLeanType => typeof t !== "string" && t.kind === "taggedUnion";
export const isTypeofUnionType = (t: LeanType): t is TypeofUnionLeanType => typeof t !== "string" && t.kind === "typeofUnion";
export const isOpaqueType = (t: LeanType): t is OpaqueLeanType => typeof t !== "string" && t.kind === "opaque";
export const isCharCodeType = (t: LeanType): boolean => typeof t !== "string" && t.kind === "charcode";

export function collectOpaqueTypes(t: LeanType, out: Set<string>): void {
  if (typeof t === "string") return;
  switch (t.kind) {
    case "opaque":
      out.add(t.name);
      return;
    case "prod":
      collectOpaqueTypes(t.fst, out);
      collectOpaqueTypes(t.snd, out);
      return;
    case "fun":
      collectOpaqueTypes(t.dom, out);
      collectOpaqueTypes(t.cod, out);
      return;
    case "list":
    case "jsSet":
    case "option":
    case "nullish":
    case "async":
    case "except":
      collectOpaqueTypes(t.elem, out);
      return;
    case "outcome":
      collectOpaqueTypes(t.state, out);
      collectOpaqueTypes(t.ret, out);
      return;
    case "tryExcept":
      collectOpaqueTypes(t.state, out);
      collectOpaqueTypes(t.ok, out);
      return;
    case "record":
      for (const f of t.fields) collectOpaqueTypes(f.type, out);
      return;
    case "taggedUnion":
      for (const b of t.branches) collectOpaqueTypes(b.payload, out);
      return;
    case "typeofUnion":
      for (const b of t.branches) collectOpaqueTypes(b.type, out);
      return;
    case "never":
    case "charcode":
      return;
  }
}

/** Inject a payload expression into branch `idx` (0-based) of a right-nested `Sum` of length `len`. */
export function taggedUnionInj(idx: number, len: number, payloadCode: string): string {
  let code = idx === len - 1 ? payloadCode : `(Sum.inl ${payloadCode})`;
  for (let i = 0; i < idx; i++) code = `(Sum.inr ${code})`;
  return code;
}

/** Build a pattern for branch `idx` (0-based) of a right-nested `Sum` of length `len`. */
export function taggedUnionPat(idx: number, len: number, binder: string): string {
  let pat = idx === len - 1 ? binder : `(Sum.inl ${binder})`;
  for (let i = 0; i < idx; i++) pat = `(Sum.inr ${pat})`;
  return pat;
}

export function funTypeOfSig(paramTypes: LeanType[], returnType: LeanType): LeanType {
  let t = returnType;
  for (let i = paramTypes.length - 1; i >= 0; i--) t = funType(paramTypes[i]!, t);
  return t;
}

/** Build a right-nested tuple expression from >= 1 components. */
export function tupleExpr(parts: string[]): string {
  if (parts.length === 0) return "()";
  let code = parts[parts.length - 1]!;
  for (let i = parts.length - 2; i >= 0; i--) code = `(${parts[i]}, ${code})`;
  return code;
}

/** Project component `idx` (0-based) out of a right-nested tuple of length `len`. */
export function tupleProj(base: string, idx: number, len: number): string {
  if (len === 1) return base;
  let code = base;
  for (let i = 0; i < idx; i++) code = `(${code}.2)`;
  if (idx < len - 1) code = `(${code}.1)`;
  return code;
}

/** Return the top-level components of a tuple type, respecting its exact arity
 *  so nested tuples like `[A, [B, C]]` return `[A, [B, C]]` rather than `[A, B, C]`. */
export function flattenProd(t: LeanType): LeanType[] | undefined {
  if (typeof t === "string" || t.kind !== "prod") return undefined;
  const arity = t.arity ?? 2;
  const out: LeanType[] = [];
  let cur: LeanType = t;
  for (let i = 0; i < arity - 1; i++) {
    if (typeof cur === "string" || cur.kind !== "prod") break;
    out.push(cur.fst);
    cur = cur.snd;
  }
  out.push(cur);
  return out;
}
