const TABLE = new Map<string, number>([
  ["a", 1],
  ["b", 2],
]);

class Mutator {
  static {
    TABLE.set("a", 99);
  }
}

export function lookupCode(k: string): number {
  return TABLE.get(k) ?? 0;
}
