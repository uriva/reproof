// Unsupported: local array `a` is aliased by `b` before in-place `a.sort(...)`.
export function sortAliased(xs: readonly number[]): number[] {
  const a = [...xs];
  const b = a;
  a.sort((x, y) => x - y);
  return b;
}
