// Refactor: replace O(k) indexOf lookups with an O(1) null-prototype rank table.
interface Entry {
  id: number;
  kind: string;
}

const KIND_RANK: Partial<Record<string, number>> = Object.assign(Object.create(null), {
  base: 0,
  body: 1,
  overlay: 2,
  chrome: 3,
});

export function orderEntries(entries: readonly Entry[]): Entry[] {
  return [...entries].sort(
    (a, b) => (KIND_RANK[a.kind] ?? -1) - (KIND_RANK[b.kind] ?? -1),
  );
}
