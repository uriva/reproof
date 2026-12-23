// new Set() + for-of partition with .has() -> declarative .filter().
// Before: imperative for-of loop partitioning items into removed and remaining.
export function partitionRemoved(
  items: string[],
  toRemove: string[],
): [string[], string[]] {
  const removeSet = new Set(toRemove);
  const removed: string[] = [];
  const remaining: string[] = [];
  for (const item of items) {
    if (removeSet.has(item)) {
      removed.push(item);
      continue;
    }
    remaining.push(item);
  }
  return [removed, remaining];
}
