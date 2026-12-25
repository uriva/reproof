// Lean type representation shared by the translator, the library-inference
// engine, and the counterexample search.

export interface RecordField {
  name: string;
  type: LeanType;
}

export type LeanType =
  | "Int"
  | "Bool"
  | "String"
  | "Unit"
  | { kind: "prod"; fst: LeanType; snd: LeanType }
  | { kind: "fun"; dom: LeanType; cod: LeanType }
  | { kind: "list"; elem: LeanType }
  | { kind: "option"; elem: LeanType }
  | { kind: "async"; elem: LeanType }
  | { kind: "record"; fields: RecordField[] }
  | { kind: "opaque"; name: string }
  | { kind: "charcode" };

export type ProdLeanType = Extract<LeanType, { kind: "prod" }>;
export type FunLeanType = Extract<LeanType, { kind: "fun" }>;
export type ListLeanType = Extract<LeanType, { kind: "list" }>;
export type OptionLeanType = Extract<LeanType, { kind: "option" }>;
export type AsyncLeanType = Extract<LeanType, { kind: "async" }>;
export type RecordLeanType = Extract<LeanType, { kind: "record" }>;
export type OpaqueLeanType = Extract<LeanType, { kind: "opaque" }>;

export function leanTypeCode(t: LeanType): string {
  if (typeof t === "string") return t;
  switch (t.kind) {
    case "prod":
      return `(${leanTypeCode(t.fst)} × ${leanTypeCode(t.snd)})`;
    case "fun":
      return `(${leanTypeCode(t.dom)} → ${leanTypeCode(t.cod)})`;
    case "list":
      return `(List ${leanTypeCode(t.elem)})`;
    case "option":
      return `(Option ${leanTypeCode(t.elem)})`;
    case "async":
      return `(TsAsync ${leanTypeCode(t.elem)})`;
    case "record": {
      if (t.fields.length === 0) return "Unit";
      let code = leanTypeCode(t.fields[t.fields.length - 1]!.type);
      for (let i = t.fields.length - 2; i >= 0; i--) {
        code = `(${leanTypeCode(t.fields[i]!.type)} × ${code})`;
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
    case "prod":
      return `prod(${typeKey(t.fst)},${typeKey(t.snd)})`;
    case "fun":
      return `fun(${typeKey(t.dom)},${typeKey(t.cod)})`;
    case "list":
      return `list(${typeKey(t.elem)})`;
    case "option":
      return `option(${typeKey(t.elem)})`;
    case "async":
      return `async(${typeKey(t.elem)})`;
    case "record":
      return `record(${t.fields.map((f) => `${f.name}:${typeKey(f.type)}`).join(",")})`;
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
export const funType = (dom: LeanType, cod: LeanType): LeanType => ({ kind: "fun", dom, cod });
export const listType = (elem: LeanType): LeanType => ({ kind: "list", elem });
export const optionType = (elem: LeanType): LeanType => ({ kind: "option", elem });
export const asyncType = (elem: LeanType): LeanType => ({ kind: "async", elem });
export const recordType = (fields: RecordField[]): RecordLeanType => ({
  kind: "record",
  fields: [...fields].sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0)),
});
export const opaqueType = (name: string): OpaqueLeanType => ({ kind: "opaque", name });
export const charCodeType: LeanType = { kind: "charcode" };

export const isProdType = (t: LeanType): t is ProdLeanType => typeof t !== "string" && t.kind === "prod";
export const isFunType = (t: LeanType): t is FunLeanType => typeof t !== "string" && t.kind === "fun";
export const isListType = (t: LeanType): t is ListLeanType => typeof t !== "string" && t.kind === "list";
export const isOptionType = (t: LeanType): t is OptionLeanType => typeof t !== "string" && t.kind === "option";
export const isAsyncType = (t: LeanType): t is AsyncLeanType => typeof t !== "string" && t.kind === "async";
export const isRecordType = (t: LeanType): t is RecordLeanType => typeof t !== "string" && t.kind === "record";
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
    case "option":
    case "async":
      collectOpaqueTypes(t.elem, out);
      return;
    case "record":
      for (const f of t.fields) collectOpaqueTypes(f.type, out);
      return;
    case "charcode":
      return;
  }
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

/** Flatten a right-nested tuple type: (A × (B × C)) -> [A, B, C]. */
export function flattenProd(t: LeanType): LeanType[] | undefined {
  if (typeof t === "string") return undefined;
  if (t.kind !== "prod") return undefined;
  const out: LeanType[] = [t.fst];
  let cur: LeanType = t.snd;
  while (typeof cur !== "string" && cur.kind === "prod") {
    out.push(cur.fst);
    cur = cur.snd;
  }
  out.push(cur);
  return out;
}
