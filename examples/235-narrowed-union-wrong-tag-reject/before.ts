type Alpha = { kind: "alpha"; x: number };
type Beta = { kind: "beta"; x: number };
type Pair = Alpha | Beta;

function takeBeta(b: Beta): number {
  return b.x + 1;
}

export function formatStatus(p: Pair): number {
  if (p.kind === "alpha") {
    return takeBeta(p as unknown as Beta);
  }
  return takeBeta(p);
}
