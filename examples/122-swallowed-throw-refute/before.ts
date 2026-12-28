// Semantic regression: swallowing a thrown validation error instead of propagating it.
function assertPositive(n: number): number {
  if (n <= 0) {
    throw new RangeError("must be positive");
  }
  return n;
}

export function parsePositive(n: number): number {
  return assertPositive(n) * 10;
}
