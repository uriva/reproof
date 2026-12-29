export function sumWithSideEffect(xs: number[]): number {
  return xs.reduce((acc: number, x: number) => acc + x, 0) + xs.length;
}
