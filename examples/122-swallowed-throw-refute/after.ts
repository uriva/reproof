// Buggy refactor: catches and swallows the RangeError by returning 0.
function assertPositive(n: number): number {
  if (n <= 0) {
    throw new RangeError("must be positive");
  }
  return n;
}

export function parsePositive(n: number): number {
  try {
    return assertPositive(n) * 10;
  } catch {
    return 0;
  }
}
