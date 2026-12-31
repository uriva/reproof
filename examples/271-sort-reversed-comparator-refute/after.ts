// Bug: reversed comparator sorts descending instead of ascending.
export function sortNums(xs: readonly number[]): number[] {
  return [...xs].sort((a, b) => b - a);
}
