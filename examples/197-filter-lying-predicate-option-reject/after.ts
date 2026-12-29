export function totalLengths(xs: (string | null)[]): number {
  return xs
    .filter((x): x is string => true)
    .map((x) => x.length)
    .reduce((a, b) => a + b, 0);
}
