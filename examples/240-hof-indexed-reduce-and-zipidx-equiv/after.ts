export function transformScores(xs: number[]): number {
  const weighted = xs.reduce((acc: number, x: number, i: number) => acc + x * (i + 1), 0);
  const shifted = xs.map((x, i) => x + i);
  const hasMatch = xs.some((v, idx) => v === idx) ? 1 : 0;
  const firstAbove = xs.find((v, idx) => v > idx) ?? 0;
  return weighted + shifted.length + hasMatch + firstAbove;
}
