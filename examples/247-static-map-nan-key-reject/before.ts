export function lookupVal(n: number, k: number): number {
  const m = new Map<number, number>([[n, 1]]);
  return m.get(k) ?? 0;
}
