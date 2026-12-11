// Hermetic kernel for the gamla `stack` CPU rewrite (uriva/gamlajs,
// src/juxt.ts). The old implementation is
//   pipe(values => zip([functions, values]), map(([f, x]) => f(x)))
// i.e. zip the parallel function/value arrays into [f, x] pairs
// (truncating to the shorter length), then map-apply each pair. For
// two pairs the zip+apply is the `before` body below, with the
// functions and values universally quantified.
export function applied(a: number, b: number, f: (x: number) => number, g: (x: number) => number): number[] {
  const pairs: [(x: number) => number, number][] = [[f, a], [g, b]];
  return pairs.map((p: [(x: number) => number, number]) => p[0](p[1]));
}
