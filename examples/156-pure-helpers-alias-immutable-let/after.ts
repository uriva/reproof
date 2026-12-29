import { DEFAULT_PREFIX, readScore } from "./helpers.js";

interface TaggedScore {
  label: string;
  score: number;
}

function formatEntryImpl(entry: TaggedScore): string {
  const s = readScore(entry);
  const tag = entry.label.toUpperCase();
  if (!Number.isInteger(s)) {
    return "";
  }
  return s > 0 ? DEFAULT_PREFIX + tag : tag;
}

export const formatEntry = formatEntryImpl;
