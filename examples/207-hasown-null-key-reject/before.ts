export function hasEntry(table: Record<string, number>, key: string | null): boolean {
  return Object.hasOwn(table, key);
}
