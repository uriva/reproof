export function transformScores(xs: number[]): number {
  let weighted = 0;
  for (let i = 0; i < xs.length; i++) {
    weighted = weighted + xs[i]! * (i + 1);
  }
  const shifted: number[] = [];
  for (let i = 0; i < xs.length; i++) {
    shifted.push(xs[i]! + i);
  }
  const hasMatch = xs.some((x, i) => x === i) ? 1 : 0;
  const firstAbove = xs.find((x, i) => x > i) ?? 0;
  return weighted + shifted.length + hasMatch + firstAbove;
}
