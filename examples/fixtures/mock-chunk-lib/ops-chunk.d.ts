import { s as ItemInfo, e as EntryHolder, u as ItemInput } from "./types-chunk.js";
declare function findItem(raw: string): ItemInfo | null;
declare function normItem(input: ItemInput): string | null;
declare function mutateHolder(holder: EntryHolder): number;
export { findItem as f, normItem as h, mutateHolder as m };
