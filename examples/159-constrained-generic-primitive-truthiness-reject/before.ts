// Negative soundness test: `{ length: number }` is satisfied by `""`,
// which is falsy, so `Boolean(x)` is NOT equivalent to `x !== null`.
export function isPresent<T extends { length: number }>(x: T | null): boolean {
  return Boolean(x);
}
