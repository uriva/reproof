// Imperative Set-based partition loop -> library juxt/filter/complement composition.
// After: Lean proof rests on inferred definitions of the imported library combinators.
import { complement, filter, juxt } from "gamla";

export function partitionItems(
  items: string[],
  excluded: string[],
): [string[], string[]] {
  const excludedSet = new Set(excluded);
  const isExcluded = (item: string) => excludedSet.has(item);
  return juxt(filter(isExcluded), filter(complement(isExcluded)))(items);
}
