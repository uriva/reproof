// Hermetic kernel for the gamla `complement` CPU rewrite
// (uriva/gamlajs, src/composition.ts). The new implementation calls f
// directly and negates its result, handling a gamla-promise result via
// result.then(v => !v) -- for a synchronous predicate that is the
// `after` body. Stated assumptions, by inspection of the real diff:
// f receives all call arguments (the kernel fixes one); a promise
// result is continued with a direct .then on the promise itself, as
// the old pipe stage did, and a rejection propagates unchanged; sync
// throws propagate unchanged. One errorBoundry layer (builder-framed
// inside complement, preserving the old pipe layer's single suffix,
// located in composition.ts). First-stage this binding is preserved:
// f is invoked as stages[0](...x) on the retained [f, not] stage
// array, the same member-call shape (this = that array) the old pipe
// first stage received.
export function negated(x: number, pred: (x: number) => boolean): boolean {
  return !pred(x);
}
