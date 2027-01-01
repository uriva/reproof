export type MaybeEntry = { label: string } | string | null;

export function hasLabel(entry: MaybeEntry): boolean {
  return typeof entry === "object" && "label" in entry;
}
