// Behaviour change: `id != null` treats `0` as truthy (returns 1 instead of -1).
export function formatId(id: number | null): number {
  if (id != null) {
    return id + 1;
  }
  return -1;
}
