export function clampMetric(value: number): number {
  if (!Number.isFinite(value)) {
    return 0;
  }
  return value + 1;
}
