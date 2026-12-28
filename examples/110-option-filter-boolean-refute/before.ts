// Regression: `.filter(Boolean)` on `(number | null)[]` drops `0` as well as `null`.
export function keepTruthy(values: (number | null)[]): (number | null)[] {
  return values.filter(Boolean);
}
