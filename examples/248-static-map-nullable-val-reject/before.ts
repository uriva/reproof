const TABLE = new Map<string, number | null>([
  ["a", null],
  ["b", 2],
]);

export function lookupVal(k: string): number {
  return TABLE.get(k) ?? 0;
}
