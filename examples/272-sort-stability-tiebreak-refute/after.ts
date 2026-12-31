// Bug: secondary tie-breaker breaks original-order stability for equal ranks.
interface Item {
  rank: number;
  id: number;
}

export function sortItems(items: readonly Item[]): Item[] {
  return [...items].sort((a, b) => (a.rank !== b.rank ? a.rank - b.rank : a.id - b.id));
}
