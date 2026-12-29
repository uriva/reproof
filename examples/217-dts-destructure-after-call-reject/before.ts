import { touchInlineBox } from "mock-ver-lib";

export function readCount(box: { count: number }): number {
  const { count } = box;
  touchInlineBox(box);
  return count;
}
