import { sharedLimit } from "./state.js";

export function withinLimit(n: number): boolean {
  return !(n > sharedLimit);
}
