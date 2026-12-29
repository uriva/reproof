export function countUnique(xs: string[]): number {
  return [...new Set(xs)].length;
}
