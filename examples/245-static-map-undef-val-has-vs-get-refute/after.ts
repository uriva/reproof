const TABLE = new Map<string, string | undefined>([
  ["a", undefined],
  ["b", "ok"],
]);

export function hasKey(k: string): boolean {
  return TABLE.get(k) !== undefined;
}
