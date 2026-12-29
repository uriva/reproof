export interface Bounds {
  low: number;
  high: number;
}

export function clampRange(x: number, bounds: Bounds): number {
  if (x < bounds.low) return bounds.low;
  if (x > bounds.high) return bounds.high;
  return x;
}
