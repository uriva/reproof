export function shiftByIndex(xs: number[]): number[] {
  return xs.map((x, i) => x + i + 1);
}
