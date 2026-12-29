import type { BoxState } from "mock-ver-lib";
import { touchBox } from "mock-ver-lib";

export function readLater(box: BoxState): number {
  const c = box.count + 1;
  touchBox(box);
  return c;
}
