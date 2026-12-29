export interface ItemInfo {
  label?: string;
}

// UNSOUND refactor: assumes `info` is undefined in the falsy branch of `if (info?.label)`.
export function describeInfo(info: ItemInfo | undefined): string {
  if (info?.label) {
    return info.label;
  }
  return "missing";
}
