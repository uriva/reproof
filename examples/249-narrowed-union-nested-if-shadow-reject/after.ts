type A = { kind: "a"; x: number };
type B = { kind: "b"; x: number };
type U = A | B;

export function pickValue(u: U): number {
  return u.kind === "a" ? 99 : 0;
}
