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

export const eloRatings = (
  winnerRating: number,
  loserRating: number,
  kFactor: number,
  expectedScore: (a: number, b: number) => number,
  calcDelta: (k: number, target: number, exp: number) => number,
): RatingResult => {
  const winnerDelta = calcDelta(kFactor, 1, expectedScore(winnerRating, loserRating));
  const loserDelta = calcDelta(kFactor, 0, expectedScore(loserRating, winnerRating));
  return {
    newWinnerRating: winnerRating + winnerDelta,
    newLoserRating: loserRating + loserDelta,
    winnerDelta,
    loserDelta,
  };
};

const isRecentPair = (hasRecent: (key: string) => boolean) => ({ a, b }: Pair): boolean =>
  hasRecent(`${a}-${b}`) || hasRecent(`${b}-${a}`);

export const filterFreshPairs = (
  pairs: Pair[],
  hasRecent: (key: string) => boolean,
): Pair[] => {
  const freshPairs = pairs.filter((pair) => !isRecentPair(hasRecent)(pair));
  return freshPairs.length > 0 ? freshPairs : pairs;
};
