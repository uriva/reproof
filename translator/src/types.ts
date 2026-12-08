// Lean type representation shared by the translator, the library-inference
// engine, and the counterexample search.

export type LeanType =
  | "Int"
  | "Bool"
  | "String"
  | { kind: "prod"; fst: LeanType; snd: LeanType }
  | { kind: "fun"; dom: LeanType; cod: LeanType }
  | { kind: "list"; elem: LeanType };

export type ProdLeanType = Extract<LeanType, { kind: "prod" }>;
export type FunLeanType = Extract<LeanType, { kind: "fun" }>;
export type ListLeanType = Extract<LeanType, { kind: "list" }>;

export function leanTypeCode(t: LeanType): string {
  if (typeof t === "string") return t;
  switch (t.kind) {
    case "prod":
      return `(${leanTypeCode(t.fst)} × ${leanTypeCode(t.snd)})`;
    case "fun":
      return `(${leanTypeCode(t.dom)} → ${leanTypeCode(t.cod)})`;
    case "list":
      return `(List ${leanTypeCode(t.elem)})`;
  }
}

export function sameLeanType(a: LeanType, b: LeanType): boolean {
  return leanTypeCode(a) === leanTypeCode(b);
}

export const prodType = (fst: LeanType, snd: LeanType): LeanType => ({ kind: "prod", fst, snd });
export const funType = (dom: LeanType, cod: LeanType): LeanType => ({ kind: "fun", dom, cod });
export const listType = (elem: LeanType): LeanType => ({ kind: "list", elem });

export const isProdType = (t: LeanType): t is ProdLeanType => typeof t !== "string" && t.kind === "prod";
export const isFunType = (t: LeanType): t is FunLeanType => typeof t !== "string" && t.kind === "fun";
export const isListType = (t: LeanType): t is ListLeanType => typeof t !== "string" && t.kind === "list";

export function funTypeOfSig(paramTypes: LeanType[], returnType: LeanType): LeanType {
  let t = returnType;
  for (let i = paramTypes.length - 1; i >= 0; i--) t = funType(paramTypes[i]!, t);
  return t;
}

/** Flatten a right-nested tuple type: (A × (B × C)) -> [A, B, C]. */
export function flattenProd(t: LeanType): LeanType[] | undefined {
  if (typeof t === "string") return undefined;
  if (t.kind === "list" || t.kind === "fun") return undefined;
  const out: LeanType[] = [t.fst];
  let cur: LeanType = t.snd;
  while (typeof cur !== "string" && cur.kind === "prod") {
    out.push(cur.fst);
    cur = cur.snd;
  }
  out.push(cur);
  return out;
}
