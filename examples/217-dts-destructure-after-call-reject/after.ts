import { touchInlineBox } from "mock-ver-lib";

export function readCount(box: { count: number }): number {
  touchInlineBox(box);
  const { count } = box;
  return count;
}
