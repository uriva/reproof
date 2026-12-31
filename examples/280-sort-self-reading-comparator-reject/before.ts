// Unsupported: comparator reads the array being sorted in place (implementation-defined intermediate state).
export function sortSelfRead(xs: readonly number[]): number[] {
  const a = [...xs];
  a.sort((x, y) => (a[0] ?? 0) + x - y);
  return a;
}
