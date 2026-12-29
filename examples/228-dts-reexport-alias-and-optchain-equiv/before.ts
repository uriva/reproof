import type { EntryHolder } from "mock-chunk-lib";
import { findItem, normItem } from "mock-chunk-lib";

export function describeHolder(raw: string, holder: EntryHolder): string | null {
  if (Boolean(holder.item?.tags?.length)) {
    return "tagged";
  }
  const found = findItem(raw);
  if (!found) {
    return null;
  }
  return normItem(found);
}
