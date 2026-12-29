import { stampValue } from "./stamp";

export function combineStamps(a: string, b: string): string {
  const first = stampValue(a);
  const second = stampValue(b);
  return `${first}:${second}`;
}
