import type { EntryHolder } from "mock-chunk-lib";
import { mutateHolder } from "mock-chunk-lib";

export function checkTagsAfterMutate(holder: EntryHolder): boolean {
  const had = Boolean(holder.item?.tags?.length);
  mutateHolder(holder);
  return had;
}
