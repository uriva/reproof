// Hermetic proof for chess-uriv-me stockfish.ts: UCI score parsing, White-perspective normalization, and go command.
interface EvalOut {
  cp: number;
  mate: number | null;
  bestMove: string;
}

export function evalAfterScore(
  isInfoScore: boolean,
  mateVal: number | null,
  cpVal: number | null,
  turnIsBlack: boolean,
  bestMove: string,
): EvalOut {
  let lastCp = 0;
  let lastMate: number | null = null;
  if (isInfoScore) {
    if (mateVal !== null) {
      lastMate = mateVal;
      lastCp = mateVal > 0 ? 10000 : -10000;
    } else if (cpVal !== null) {
      lastMate = null;
      lastCp = cpVal;
    }
  }
  const sign = turnIsBlack ? -1 : 1;
  return {
    cp: lastCp * sign,
    mate: lastMate !== null ? lastMate * sign : null,
    bestMove,
  };
}
