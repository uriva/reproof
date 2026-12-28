export function pruneWindow(
  chunks: Array<string[]>,
  initialCount: number,
  start: number,
  end: number,
  limit: number,
  fromTail = false,
): { removed: number; remaining: number } {
  let remaining = initialCount;
  let removed = 0;
  for (let step = 0; step < end - start; step++) {
    let idx = start + step;
    if (fromTail) {
      idx = end - 1 - step;
    }
    const chunk = chunks[idx];
    if (chunk) {
      remaining -= chunk.length;
    }
    removed++;
    if (remaining <= limit) break;
  }
  return { removed, remaining };
}
