// Hermetic kernel for the gamla `complement` CPU rewrite
// (uriva/gamlajs, src/composition.ts). The old implementation is
//   pipe(f, not)
// i.e. apply f to all arguments, then negate the result. The kernel
// fixes one numeric argument and a pure boolean predicate, universally
// quantified; the application-then-negation order is the `before` body.
export function negated(x: number, pred: (x: number) => boolean): boolean {
  const r = pred(x);
  return !r;
}
