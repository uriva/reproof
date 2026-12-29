import { DEFAULT_PREFIX } from "./helpers.js";

interface TaggedScore {
  label: string;
  score: number;
}

export function formatEntry(entry: TaggedScore): string {
  const tag = entry.label.toUpperCase();
  if (!Number.isInteger(entry.score)) {
    return "";
  }
  return entry.score > 0 ? DEFAULT_PREFIX + tag : tag;
}
