// Hermetic kernel for the gamla `mapCat` CPU rewrite (uriva/gamlajs,
// src/map.ts). The old implementation is
//   pipe(map(f), reduce((a, b) => a.concat(b), () => []))
// i.e. map f over the input, then fold the chunks left with concat
// starting from []. `append` below universally quantifies that concat
// step (a pure (chunk, chunk) -> chunk function) and `init` universally
// quantifies the [] accumulator seed (empty literals are outside the
// subset); the fold over the first three chunks is the `before` body. Reads of xs[0..2] use the
// subset's list-indexing default, identically on both sides.
export function cat3(xs: number[], f: (x: number) => number[], append: (a: number[], b: number[]) => number[], init: number[]): number[] {
  return append(append(append(init, f(xs[0])), f(xs[1])), f(xs[2]));
}
