// Buggy refactor: uses `weights.length - step` instead of `weights.length - 1 - step`.
export function pruneWindow(
  weights: number[],
  limit: number,
  fromTail = false,
): { removed: number; remaining: number } {
  let remaining = 10;
  let removed = 0;
  for (let step = 0; step < weights.length; step++) {
    const idx = fromTail ? weights.length - step : step;
    remaining -= weights[idx]!;
    removed++;
    if (remaining <= limit) break;
  }
  return { removed, remaining };
}
