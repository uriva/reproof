// Hermetic kernel for the gamla `pipe` CPU rewrite (uriva/gamlajs,
// src/composition.ts). The new implementation is a direct loop over the
// stage array (runStages): current = fs[0](...x), then for i = 1..n-1
// current = fs[i](current). For three synchronous stages the loop body
// unrolled is the sequential form below -- that spec is the `after` body.
// Stated assumptions, by inspection of the real diff: stages apply left
// to right, each to the previous result; the promise check happens
// BEFORE each stage application (if the current value is a gamla
// promise, the remaining stages continue in its .then) exactly as the
// old reduceHelper checked at the top of every iteration. Outside this
// pure kernel, covered in gamla by old-vs-new differential JS checks:
// async/thenable chaining and rejection propagation, the final stage's
// promise returned as-is, first-stage spread (...x) and this-binding
// (fs[0](...x) member call, later stages called as plain locals), and
// errorBoundry suffixes (pipe still wrapped in exactly one errorBoundry).
export function pipe3(x: number, f: (x: number) => number, g: (x: number) => number, h: (x: number) => number): number {
  const a = f(x);
  const b = g(a);
  return h(b);
}
