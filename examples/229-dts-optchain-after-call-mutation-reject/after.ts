import type { EntryHolder } from "mock-chunk-lib";
import { mutateHolder } from "mock-chunk-lib";

export function checkTagsAfterMutate(holder: EntryHolder): boolean {
  mutateHolder(holder);
  return Boolean(holder.item?.tags?.length);
}
