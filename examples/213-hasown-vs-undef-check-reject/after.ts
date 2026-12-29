export function hasKey(table: Record<string, number | undefined>, key: string): boolean {
  return table[key] !== undefined;
}
