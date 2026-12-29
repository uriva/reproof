// A lying `.filter((x): x is string => true)` predicate on `(string | null)[]`
// must NEVER narrow `Option String` to `String`.
export function totalLengths(xs: (string | null)[]): number {
  return xs
    .filter((x): x is string => x !== null)
    .map((x) => x.length)
    .reduce((a, b) => a + b, 0);
}
