// Hermetic kernel for eliminating nested letIn in silly-nlp Diff 2.
// gamla's letIn(value, fn) passes value to fn; withStrings models the
// two nested letIn calls in approximateSemanticEquality (an object destructured
// to xSimple/ySimple, then a two-element array destructured to longer/shorter -
// passing the components directly is the array construction/destructuring).
// normalize models removeNonSemanticDifferences, len models String.length,
// thresholdOf models Math.round(0.2 * len(shorter)), and fuzzyNonempty models
// nonempty(fuzzySearch(...)). All are universally quantified (hence pure in
// the Lean semantics, matching the pure string operations in the target).
// The same letIn-to-consts elimination is applied at three further sites
// (dictionarySlug, telegramHandlesInText, secretsInText), each a single
// letIn whose body becomes plain consts; the target test suite covers them.
export function withStrings(
  a: string,
  b: string,
  f: (a: string, b: string) => boolean,
): boolean {
  return f(a, b);
}

export function approxEq(
  x: string,
  y: string,
  normalize: (s: string) => string,
  len: (s: string) => number,
  thresholdOf: (shorter: string) => number,
  fuzzyNonempty: (
    longer: string,
    shorter: string,
    threshold: number,
  ) => boolean,
): boolean {
  return withStrings(
    normalize(x),
    normalize(y),
    (xSimple: string, ySimple: string) =>
      withStrings(
        len(xSimple) >= len(ySimple) ? xSimple : ySimple,
        len(xSimple) >= len(ySimple) ? ySimple : xSimple,
        (longer: string, shorter: string) =>
          fuzzyNonempty(longer, shorter, thresholdOf(shorter)),
      ),
  );
}
