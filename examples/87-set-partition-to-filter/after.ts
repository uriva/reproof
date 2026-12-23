// new Set() + for-of partition with .has() -> declarative .filter().
// After: declarative .filter() calls using Set.has().
export function partitionRemoved(
  items: string[],
  toRemove: string[],
): [string[], string[]] {
  const removeSet = new Set(toRemove);
  const removed = items.filter((item) => removeSet.has(item));
  const remaining = items.filter((item) => !removeSet.has(item));
  return [removed, remaining];
}
