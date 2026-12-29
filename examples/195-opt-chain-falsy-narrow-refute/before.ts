export interface ItemInfo {
  label?: string;
}

// In the falsy branch of `if (info?.label)`, `info` may still be present with `label === ""`.
export function describeInfo(info: ItemInfo | undefined): string {
  if (info?.label) {
    return info.label;
  }
  return info ? "empty" : "missing";
}
