// Hermetic kernel for the gamla `filter` CPU rewrite (uriva/gamlajs,
// src/filter.ts). The old implementation is
//   pipe(map(pairRight(f)), arr => arr.filter(second), map(head))
// i.e. map each element to the pair [x, f(x)], filter the pairs by the
// second component, then map back to the first component. That is the
// `before` body below, with `pred` universally quantified (pure boolean
// predicate), so the theorem must hold for every predicate and every list.
export function keepKept(xs: number[], pred: (x: number) => boolean): number[] {
  return xs.map((x: number) => [x, pred(x)]).filter((p: [number, boolean]) => p[1]).map((p: [number, boolean]) => p[0]);
}
