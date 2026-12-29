type A = { kind: "a"; n: number };
type B = { kind: "b"; s: string };
type C = { kind: "c"; flag: boolean };
type U = A | B | C;

export function routeCode(u: U, k: number): number {
  const base = u.kind === "a" ? u.n : -1;
  const extra = k === 3 ? 30 : 10;
  return base + extra;
}
