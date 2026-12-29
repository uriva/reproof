import type { BoxState } from "mock-ver-lib";
import { touchBox } from "mock-ver-lib";

export function sumTouches(box: BoxState, items: number[]): number {
  const init = box.count;
  let total = 0;
  for (const x of items) {
    total += init + touchBox(box) + x;
  }
  return total;
}
