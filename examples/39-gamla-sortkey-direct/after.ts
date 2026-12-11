// Hermetic kernel for the gamla `sortKey` CPU rewrite (uriva/gamlajs,
// src/array.ts). The new synchronous path decorates once -- compute
// key(x) per element and sort the pairs by the stored key (exactly what
// the old ASYNC path already did) -- instead of recomputing keys inside
// the comparator. For two elements that ordering is the `after` body:
// keys computed once into locals, then compared.
// Stated assumptions: the key function is pure -- the theorem holds for
// the pure negation key, and for pure keys the stored key equals the
// recomputed key in every comparison; for impure/stateful keys the
// call count observably changes (O(n log n) -> n), which is the point
// of the rewrite and already true of the old async path. V8's sort
// algorithm and stability for equal keys are not modelled (2-element
// kernel decides by key only). Preserved in the real diff, outside
// this kernel: key is still called via xs.map(key) (3-arg callback,
// once per element, before the scan), the deferred some(isPromise)
// scan, the async Promise.all branch verbatim, castToInt(comparator)
// comparison wrapping, fresh paired arrays (xs never mutated), and
// sparse-xs behaviour mirroring the old async paired path.
export function sortedNeg(a: number, b: number): number[] {
  const ka = 0 - a;
  const kb = 0 - b;
  return (ka <= kb) ? [a, b] : [b, a];
}
