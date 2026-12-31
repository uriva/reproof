// Unsupported: calling .sort() directly on a parameter mutates the caller's array.
export function sortNums(xs: number[]): number[] {
  xs.sort((a, b) => a - b);
  return xs;
}
