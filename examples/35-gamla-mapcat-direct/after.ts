// Hermetic kernel for the gamla `mapCat` CPU rewrite (uriva/gamlajs,
// src/map.ts). The new implementation keeps the old two phases -- first
// collect f(x) for every x (the old map phase, all calls synchronous and
// in order), then flatten by appending each chunk's elements into one
// fresh result array (the old concat fold, without re-copying the
// accumulator per chunk). Unrolled for three chunks, the accumulator
// loop is the sequential form below, with the same append step and the
// same left fold association as `before`.
// Stated assumptions, by inspection of the real diff: chunk elements are
// copied in index order (spreadable chunks per Array.concat semantics,
// holes preserved; non-spreadable chunks appended whole); if any f(x)
// is a gamla promise the collected results are Promise.all-ed first
// (thenable results assimilated exactly as the old map phase did) and
// flattening happens on the resolved chunks, and errorBoundry layers
// (inner around collect, outer around the whole) reproduce the old
// map/pipe suffix counts. All of that -- async, holes, spreadable
// flags, shared-array read timing, error suffixes -- is outside this
// pure kernel and covered in gamla by old-vs-new differential JS checks.
export function cat3(xs: number[], f: (x: number) => number[], append: (a: number[], b: number[]) => number[], init: number[]): number[] {
  const r0 = append(init, f(xs[0]));
  const r1 = append(r0, f(xs[1]));
  return append(r1, f(xs[2]));
}
