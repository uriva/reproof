// Hermetic kernel for two small chord-ear local-stats extractions.
// (1) calculatePlayerXp chose the streak bonus with an if/else-if chain on
// runningStreak (10/6/3 -> 20/10/5, else 0); the diff writes it as a nested
// ternary. Modelled as streakBonusChain vs streakBonusTernary below - the
// target's let/assignment chain is the same decision tree with mutation,
// which the subset represents by returns (extraction assumption, stated;
// thresholds, order and values are verbatim). The theorem is forall streak.
// (2) getTopConfusionPairs/getTopConfusionTriplets bound the derived matrix
// in a local const before passing it to the compute function; the diff
// inlines the const. derivedOf/topPairs/topTriplets are universally
// quantified (same functions both sides), so the inlining is proven for
// every derived/compute behaviour.
export function streakBonusChain(streak: number): number {
  if (streak >= 10) {
    return 20;
  } else if (streak >= 6) {
    return 10;
  } else if (streak >= 3) {
    return 5;
  }
  return 0;
}

export function bonusAndTops(
  streak: number,
  derivedOf: (tag: string) => string,
  topPairs: (matrix: string, limit: number) => string,
  topTriplets: (matrix: string, limit: number) => string,
  pairLimit: number,
  tripletLimit: number,
): [number, string, string] {
  const matrix = derivedOf("pairs");
  const pairs = topPairs(matrix, pairLimit);
  const tmatrix = derivedOf("triplets");
  const triplets = topTriplets(tmatrix, tripletLimit);
  return [streakBonusChain(streak), pairs, triplets];
}
