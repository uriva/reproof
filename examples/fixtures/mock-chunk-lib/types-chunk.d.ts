interface ItemInfo {
  code: number;
  tags?: string[] | undefined;
}
interface EntryHolder {
  item?: ItemInfo | null;
}
type ItemInput = ItemInfo | string;
export { ItemInfo as s, EntryHolder as e, ItemInput as u };
