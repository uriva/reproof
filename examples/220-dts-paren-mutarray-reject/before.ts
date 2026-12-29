import { touchArr } from "mock-ver-lib";

export function touchTwice(): number {
  const a: number[] = [1];
  touchArr((a));
  a.push(2);
  return touchArr((a));
}
