import type { BoxState } from "mock-ver-lib";
import { touchBox } from "mock-ver-lib";

export function readLater(box: BoxState): number {
  const read = (d: number) => box.count + d;
  touchBox(box);
  return read(1);
}
