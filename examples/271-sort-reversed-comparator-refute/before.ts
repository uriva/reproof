export function sortNums(xs: readonly number[]): number[] {
  return [...xs].sort((a, b) => a - b);
}
