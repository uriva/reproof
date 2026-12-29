type Alpha = { kind: "alpha"; x: number };
type Beta = { kind: "beta"; x: number };
type Pair = Alpha | Beta;

export function formatStatus(p: Pair): number {
  return p.x + 1;
}
