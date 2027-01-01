export type EntryOrText = { label: string } | string;

export function hasLabel(entry: EntryOrText): boolean {
  return "label" in entry;
}
