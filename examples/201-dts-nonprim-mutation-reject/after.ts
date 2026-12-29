import type { BoxState } from "mock-ver-lib";
import { touchBox } from "mock-ver-lib";

export function readAfterTouch(box: BoxState): number {
  const n = box.count;
  touchBox(box);
  return n;
}
