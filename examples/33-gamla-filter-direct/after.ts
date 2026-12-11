// Hermetic kernel for the gamla `filter` CPU rewrite (uriva/gamlajs,
// src/filter.ts). The new implementation is a single direct loop
//   for (const x of xs) if (f(x)) result.push(x)
// which computes exactly List.filter pred xs for a pure synchronous
// predicate -- that spec is the `after` body below. Stated assumptions,
// by inspection of the real diff: the loop pushes x iff the predicate
// result is truthy, in input order, calling the predicate once per
// element in order; async predicates (promise results collected and
// Promise.all-ed, order preserved) and errorBoundry location suffixes
// are outside this pure kernel and are unchanged in shape (still wrapped
// in errorBoundry) in the real diff, covered there by the test suite.
// Also outside the kernel (Int elements cannot be promises): the old
// composition went through juxt(identity, f), so a promise-like ELEMENT
// was awaited and its rejection rejected the whole filter. The real
// loop mirrors that tail case explicitly (Promise.all([x, f(x)]) entry
// when x or f(x) is a gamla promise, kept values {v}-wrapped so the
// final Promise.all cannot assimilate synchronously kept thenables);
// differential old-vs-new JS checks cover it. This was an initially
// missed correspondence, caught by probing promise elements against
// the old implementation -- the kernel theorem itself (pure Int list,
// pure Bool predicate) was and is correct; the gap was in the stated
// correspondence between kernel and real loop, now recorded here.
export function keepKept(xs: number[], pred: (x: number) => boolean): number[] {
  return xs.filter(pred);
}
