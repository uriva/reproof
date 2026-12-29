type A = { kind: "a"; x: number };
type B = { kind: "b"; x: number };
type U = A | B;

export function pickValue(u: U): number {
  const y = 10;
  if (u.kind === "a") {
    if (u.kind === "a") {
      const y = 99;
    }
    return y;
  }
  return 0;
}
