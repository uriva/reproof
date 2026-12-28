export function sumPrefixWhilePositive(xs: number[], limit: number): number {
  let total = 0;
  for (let i = 0; i < limit; i++) {
    const val = xs[i] ?? 0;
    if (!(val > 0)) break;
    total += val;
  }
  return total;
}
