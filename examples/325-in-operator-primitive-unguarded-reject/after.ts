export type EntryOrText = { label: string } | string;

export function hasLabel(entry: EntryOrText): boolean {
  const ok = "label" in entry;
  return ok;
}
