const TABLE = new Map<string, number>([
  ["a", 1],
  ["a", 2],
]);

export function lookupCode(k: string): number {
  return TABLE.get(k) ?? 0;
}
