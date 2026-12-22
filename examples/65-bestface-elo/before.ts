// Hermetic proof for best-face elo.ts: calculateNewRatings + fresh-pair filtering.
interface Pair {
  a: string;
  b: string;
}

interface RatingResult {
  newWinnerRating: number;
  newLoserRating: number;
  winnerDelta: number;
  loserDelta: number;
}

export function eloRatings(
  winnerRating: number,
  loserRating: number,
  kFactor: number,
  expectedScore: (a: number, b: number) => number,
  calcDelta: (k: number, target: number, exp: number) => number,
): RatingResult {
  const expectedWinner = expectedScore(winnerRating, loserRating);
  const expectedLoser = expectedScore(loserRating, winnerRating);
  const winnerDelta = calcDelta(kFactor, 1, expectedWinner);
  const loserDelta = calcDelta(kFactor, 0, expectedLoser);
  return {
    newWinnerRating: winnerRating + winnerDelta,
    newLoserRating: loserRating + loserDelta,
    winnerDelta,
    loserDelta,
  };
}

export function filterFreshPairs(
  pairs: Pair[],
  hasRecent: (key: string) => boolean,
): Pair[] {
  const validPairs: Pair[] = [];
  for (const p of pairs) {
    const pairKey = `${p.a}-${p.b}`;
    const reverseKey = `${p.b}-${p.a}`;
    if (!hasRecent(pairKey) && !hasRecent(reverseKey)) {
      validPairs.push(p);
    }
  }
  return validPairs.length > 0 ? validPairs : pairs;
}
