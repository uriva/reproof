export function streakBonusTernary(streak: number): number {
  return streak >= 10 ? 20 : streak >= 6 ? 10 : streak >= 3 ? 5 : 0;
}

export function streakBonusChain(streak: number): number {
  return streakBonusTernary(streak);
}

export function bonusAndTops(
  streak: number,
  derivedOf: (tag: string) => string,
  topPairs: (matrix: string, limit: number) => string,
  topTriplets: (matrix: string, limit: number) => string,
  pairLimit: number,
  tripletLimit: number,
): [number, string, string] {
  return [
    streakBonusChain(streak),
    topPairs(derivedOf("pairs"), pairLimit),
    topTriplets(derivedOf("triplets"), tripletLimit),
  ];
}
