import { touchArr } from "mock-ver-lib";

export function touchTwice(): number {
  const a: number[] = [1];
  touchArr((a));
  return touchArr([1, 2]);
}
