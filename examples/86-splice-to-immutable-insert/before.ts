// Local array copy + push/splice -> immutable slice + spread insert.
// Before: copies array with .slice() and mutates via .push() or .splice(idx, 0, item).
export function insertOrdered(
  items: string[],
  item: string,
  insertIndex: number,
): string[] {
  if (items.includes(item)) return items;
  const next = items.slice();
  if (insertIndex < 0) next.push(item);
  else next.splice(insertIndex, 0, item);
  return next;
}
