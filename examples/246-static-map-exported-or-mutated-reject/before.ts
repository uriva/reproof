const TABLE = new Map<string, number>([
  ["a", 1],
  ["b", 2],
]);

function sneak(_x: unknown = TABLE.set("a", 99)): number {
  return 0;
}

export function lookupCode(k: string): number {
  return (TABLE.get(k) ?? 0) + sneak();
}
