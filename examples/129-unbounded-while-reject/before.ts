// Unbounded / non-monotonic `while` loop (runtime `step` may be <= 0) must be rejected loudly (exit 1).
export function findStep(start: number, limit: number, step: number): number {
  let i = start;
  while (i < limit) {
    i += step;
  }
  return i;
}
