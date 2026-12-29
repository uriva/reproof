export function summarize(xs: number[]): number {
  const a = xs.some((x) => x > 0) ? 1 : 0;
  const b = xs.every((x) => x >= 0) ? 10 : 0;
  const c = xs.find((x) => x > 10) ?? -1;
  const d = xs.filter((x) => x > 0).map((x) => x * 2).length;
  return a + b + c + d;
}
