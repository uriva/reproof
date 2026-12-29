export function hasKey(table: Record<string, number | undefined>, key: string): boolean {
  return Object.hasOwn(table, key);
}
