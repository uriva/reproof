export function firstAboveThreshold(xs: number[], threshold: number): number {
  return xs.find((x) => x > threshold) ?? -1;
}
