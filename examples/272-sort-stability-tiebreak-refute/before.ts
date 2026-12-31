// Stable sort preserves original order among items with equal rank.
interface Item {
  rank: number;
  id: number;
}

export function sortItems(items: readonly Item[]): Item[] {
  return [...items].sort((a, b) => a.rank - b.rank);
}
