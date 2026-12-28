// Defaulted boolean flag (`fromTail = false`) selecting backward vs forward
// loop with `break`, with an off-by-one bug in `after.ts` (must be refuted, exit 2).
export function pruneWindow(
  weights: number[],
  limit: number,
  fromTail = false,
): { removed: number; remaining: number } {
  let remaining = 10;
  let removed = 0;
  if (fromTail) {
    for (let i = weights.length - 1; i >= 0; i--) {
      remaining -= weights[i]!;
      removed++;
      if (remaining <= limit) break;
    }
  } else {
    for (let i = 0; i < weights.length; i++) {
      remaining -= weights[i]!;
      removed++;
      if (remaining <= limit) break;
    }
  }
  return { removed, remaining };
}
