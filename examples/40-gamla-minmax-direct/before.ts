// Hermetic kernel for the gamla `min`/`max` key-caching rewrite
// (uriva/gamlajs, src/reduce.ts). The old synchronous reducer computed
// key(s) and key(x), discarded them when both were non-promises, and
// recomputed key(s) < key(x) -- twice per comparison pair. For a
// 2-element pure-key comparison (key = negation; min keeps the first
// element iff its key is strictly smaller, ties go to the challenger)
// that discard-and-recompute is the `before` body.
export function smaller2(a: number, b: number): number {
  const ksDiscarded = 0 - a;
  const kxDiscarded = 0 - b;
  return (0 - a < 0 - b) ? a : b;
}
