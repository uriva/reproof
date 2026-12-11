// Hermetic kernel for the gamla `stack` CPU rewrite (uriva/gamlajs,
// src/juxt.ts). The new implementation keeps the old two phases --
// first build the [f, x] pairs for i < min(functions.length,
// values.length) (reading every values[i] before any f runs, exactly
// as zip did), then apply each f to its x in order (the old map
// phase, with its deferred gamla-promise scan and Promise.all branch).
// Unrolled for two pairs that application loop is the `after` body.
// Stated assumptions, by inspection of the real diff: truncation is
// Math.min of the two lengths exactly as zip computed it (NaN length
// -> no pairs; fractional length -> ceil via i < min); non-array
// array-like/string/typed values are read by index as zip read them;
// extra call arguments are ignored (unary signature); errorBoundry
// layering reproduces the old suffix counts (pair-building throws: 1
// (pipe layer); f throws/rejects: 2 (apply/map layer + outer)). All of
// that is outside this pure two-pair kernel and is covered in gamla by
// old-vs-new differential JS checks.
export function applied(a: number, b: number, f: (x: number) => number, g: (x: number) => number): number[] {
  const r0 = f(a);
  const r1 = g(b);
  return [r0, r1];
}
