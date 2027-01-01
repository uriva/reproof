export type MaybeEntry = { label: string } | string | null;

export function hasLabel(entry: MaybeEntry): boolean {
  if (typeof entry !== "object") return false;
  return "label" in entry;
}
