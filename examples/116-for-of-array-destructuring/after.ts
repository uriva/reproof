// Refactored to .map() with a destructured array callback parameter.
export function formatPairs(rows: string[][]): string[] {
  return rows.map(([key, value]) => key + "=" + value);
}
