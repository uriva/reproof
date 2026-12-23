// Local array copy + push/splice -> immutable slice + spread insert.
// After: pure array spread without in-place mutation.
export function insertOrdered(
  items: string[],
  item: string,
  insertIndex: number,
): string[] {
  if (items.includes(item)) return items;
  return insertIndex < 0
    ? [...items, item]
    : [...items.slice(0, insertIndex), item, ...items.slice(insertIndex)];
}
