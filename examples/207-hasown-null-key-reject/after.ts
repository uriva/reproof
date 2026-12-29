export function hasEntry(table: Record<string, number>, key: string | null): boolean {
  return Object.prototype.hasOwnProperty.call(table, key);
}
