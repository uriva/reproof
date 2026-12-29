import type { EntryHolder } from "mock-chunk-lib";
import { findItem, normItem } from "mock-chunk-lib";

function hasTags(holder: EntryHolder): boolean {
  return Boolean(holder.item?.tags?.length);
}

export function describeHolder(raw: string, holder: EntryHolder): string | null {
  if (hasTags(holder)) {
    return "tagged";
  }
  const found = findItem(raw);
  if (!found) {
    return null;
  }
  return normItem(found);
}
