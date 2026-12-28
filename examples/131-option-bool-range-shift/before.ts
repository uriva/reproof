// Defaulted boolean flag (`fromTail = false` -> `Option Bool`) selecting
// backward vs forward indexed loops with `break`, returning a tuple/record
// projected from loop state in non-declaration field order.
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
  if (fromTail) {
    for (let i = end - 1; i >= start; i--) {
      const chunk = chunks[i];
      if (chunk) {
        remaining -= chunk.length;
      }
      removed++;
      if (remaining <= limit) break;
    }
  } else {
    for (let i = start; i < end; i++) {
      const chunk = chunks[i];
      if (chunk) {
        remaining -= chunk.length;
      }
      removed++;
      if (remaining <= limit) break;
    }
  }
  return { removed, remaining };
}
