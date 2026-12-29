import type { Bounds } from "@shared/bounds";

export function normalizeScore(x: number, bounds: Bounds): number {
  return x < bounds.low ? bounds.low : x > bounds.high ? bounds.high : x;
}
