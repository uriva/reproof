// Hermetic kernel for the gamla `sortKey` CPU rewrite (uriva/gamlajs,
// src/array.ts). The old synchronous path sorts with a comparator that
// recomputes key(a)/key(b) on every comparison:
//   sortCompare((a, b) => comparator(key(a), key(b)))(xs)
// For two elements with key = negation, that ordering decision is the
// `before` body below, a/b universally quantified.
export function sortedNeg(a: number, b: number): number[] {
  return (0 - a <= 0 - b) ? [a, b] : [b, a];
}
