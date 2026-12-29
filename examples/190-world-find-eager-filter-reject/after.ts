import { checkItem } from "./check";

// UNSOUND rewrite: `.filter(p)[0]` eagerly evaluates `checkItem` on every element,
// advancing TsWorld (and potentially throwing on later elements) after the first match.
export function findFirstValid(items: string[]): string | undefined {
  const kept = items.filter((item) => checkItem(item));
  return kept.length > 0 ? kept[0] : undefined;
}
