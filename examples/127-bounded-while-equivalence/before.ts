// Exact-bounded monotonic `while (i < limit && ...)` refactored to equivalent `for` + `break`.
export function sumPrefixWhilePositive(xs: number[], limit: number): number {
  let i = 0;
  let total = 0;
  while (i < limit && (xs[i] ?? 0) > 0) {
    total += xs[i] ?? 0;
    i++;
  }
  return total;
}
