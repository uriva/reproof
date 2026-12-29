import type { BoxState } from "mock-ver-lib";
import { touchBox } from "mock-ver-lib";

function step(box: BoxState): number {
  const c = box.count;
  return c + touchBox(box);
}

export function sumTouches(box: BoxState, items: number[]): number {
  let total = 0;
  for (const x of items) {
    total += step(box) + x;
  }
  return total;
}
