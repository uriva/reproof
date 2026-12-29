import { stampValue } from "./stamp";

export function combineStamps(a: string, b: string): string {
  const second = stampValue(b);
  const first = stampValue(a);
  return `${first}:${second}`;
}
