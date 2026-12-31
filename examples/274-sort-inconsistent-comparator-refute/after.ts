// Consistent comparator differs in V8 TimSort from the asymmetric comparator above.
export function sortNums(xs: readonly number[]): number[] {
  return [...xs].sort((a, b) => a - b);
}
