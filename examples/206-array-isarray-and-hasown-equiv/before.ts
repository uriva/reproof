const ALLOWED = { alpha: 1, beta: 2 } as const;

export function inspectEntry(
  val: unknown,
  items: string[] | string,
  table: Record<string, number>,
  key?: string,
): boolean {
  if (Array.isArray(val)) return true;
  if (Array.isArray(items)) return items.length > 0;
  if (Object.prototype.hasOwnProperty.call(ALLOWED, key)) return true;
  return {}.hasOwnProperty.call(table, key);
}
