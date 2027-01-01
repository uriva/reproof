export interface ScopedItem {
  label: string;
  scope?: "local" | "global";
}

export function hasScopeKey(item: ScopedItem): boolean {
  return item.scope !== undefined;
}
