// Sorting items by a fixed kind order via indexOf inside a fresh spread copy.
interface Entry {
  id: number;
  kind: string;
}

const KIND_ORDER: readonly string[] = ["base", "body", "overlay", "chrome"];

export function orderEntries(entries: readonly Entry[]): Entry[] {
  return [...entries].sort(
    (a, b) => KIND_ORDER.indexOf(a.kind) - KIND_ORDER.indexOf(b.kind),
  );
}
