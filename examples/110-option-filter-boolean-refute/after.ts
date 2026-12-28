// Behaviour change: filtering `x !== null` retains `0`, unlike `.filter(Boolean)`.
export function keepTruthy(values: (number | null)[]): (number | null)[] {
  return values.filter((x) => x !== null);
}
