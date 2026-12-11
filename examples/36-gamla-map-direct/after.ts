// Hermetic kernel for the gamla `map` CPU rewrite (uriva/gamlajs,
// src/map.ts). The new implementation is an indexed loop over a
// preallocated result array:
//   results = new Array(xs.length); for (i = 0; i < xs.length; i++)
//     results[i] = f(xs[i]);
//   results.length = i  (in case xs shrank during the loop)
// i.e. results[i] is f applied to the i-th element for every i -- the
// definition of List.map f xs, the `after` body below. Stated
// assumptions, by inspection of the real diff: f is called once per
// element in index order with exactly one argument; the gamla-promise
// scan still runs as a separate loop AFTER all f calls (breaking at
// the first promise, as Array.some did) and Promise.all branch is
// unchanged; non-array iterables take a for-of push fallback with the
// same scan. Async results, xs-mutation-during-f behaviour, errorBoundry
// wrapping and getter observation timing on results are outside this
// pure kernel and covered in gamla by old-vs-new differential JS checks.
export function mapped(xs: number[], f: (x: number) => number): number[] {
  return xs.map(f);
}
