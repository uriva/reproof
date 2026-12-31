// Asymmetric inconsistent comparator (violates antisymmetry: cmp(1,2)=0, cmp(2,1)=1).
export function sortNums(xs: readonly number[]): number[] {
  return [...xs].sort((a, b) => (a <= b ? 0 : 1));
}
