// Imperative Set-based partition loop -> library juxt/filter/complement composition.
// Before: for-of loop pushing into two mutable arrays.
export function partitionItems(
  items: string[],
  excluded: string[],
): [string[], string[]] {
  const excludedSet = new Set(excluded);
  const dropped: string[] = [];
  const kept: string[] = [];
  for (const item of items) {
    if (excludedSet.has(item)) {
      dropped.push(item);
      continue;
    }
    kept.push(item);
  }
  return [dropped, kept];
}
