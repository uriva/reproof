import { clampRange, type Bounds } from "@shared/bounds";

export function normalizeScore(x: number, bounds: Bounds): number {
  return clampRange(x, bounds);
}
