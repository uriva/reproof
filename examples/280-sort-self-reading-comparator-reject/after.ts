export function sortSelfRead(xs: readonly number[]): number[] {
  const a = [...xs];
  const first = a[0] ?? 0;
  a.sort((x, y) => first + x - y);
  return a;
}
