interface EvalOut {
  cp: number;
  mate: number | null;
  bestMove: string;
}

interface ParsedScore {
  cp: number;
  mate: number | null;
}

const MATE_CP_SENTINEL = 10000;

const parseScore = (
  isInfoScore: boolean,
  mateVal: number | null,
  cpVal: number | null,
): ParsedScore | null => {
  if (!isInfoScore) return null;
  if (mateVal !== null) {
    const score: ParsedScore = { cp: mateVal > 0 ? MATE_CP_SENTINEL : -MATE_CP_SENTINEL, mate: mateVal };
    return score;
  }
  if (cpVal !== null) {
    const score: ParsedScore = { cp: cpVal, mate: null };
    return score;
  }
  return null;
};

const normalizeEval = (
  { cp, mate }: ParsedScore,
  turnIsBlack: boolean,
  bestMove: string,
): EvalOut => {
  const sign = turnIsBlack ? -1 : 1;
  return {
    cp: cp * sign,
    mate: mate !== null ? mate * sign : null,
    bestMove,
  };
};

export const evalAfterScore = (
  isInfoScore: boolean,
  mateVal: number | null,
  cpVal: number | null,
  turnIsBlack: boolean,
  bestMove: string,
): EvalOut =>
  normalizeEval(
    parseScore(isInfoScore, mateVal, cpVal) ?? { cp: 0, mate: null },
    turnIsBlack,
    bestMove,
  );
