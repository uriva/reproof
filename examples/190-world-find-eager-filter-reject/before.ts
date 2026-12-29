import { checkItem } from "./check";

// Short-circuiting `.find(p)` stops advancing TsWorld at the first match.
export function findFirstValid(items: string[]): string | undefined {
  return items.find((item) => checkItem(item));
}
