export function bumpStat(
  curCorrect: number,
  curTotal: number,
  correct: boolean,
): number[] {
  return [curCorrect + (correct ? 1 : 0), curTotal + 1];
}

export function bumpedStats(
  curCorrect: number,
  curTotal: number,
  correct: boolean,
): number[][] {
  return [
    bumpStat(curCorrect, curTotal, correct),
    bumpStat(curCorrect, curTotal, correct),
    bumpStat(curCorrect, curTotal, correct),
  ];
}
