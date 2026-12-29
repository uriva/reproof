import type { BoxState } from "mock-ver-lib";
import { touchBox } from "mock-ver-lib";

export function readAfterTouch(box: BoxState): number {
  touchBox(box);
  return box.count;
}
