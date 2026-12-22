interface Attempt {
  correct: boolean;
  strokes: number;
}

interface AdvResult {
  canAdvance: boolean;
  canRegress: boolean;
  cleanCount: number;
  repeatCount: number;
  hesitatedCount: number;
  wrongCount: number;
  thirdPc: number;
}

const NEED_CLEAN_STRIKES = 7;
const SEQUENCE_LENGTH = 8;
const NEED_WRONG_TO_REGRESS = 4;

export const evalAndThird = (
  window: Attempt[],
  rootPc: number,
  isMajor: boolean,
): AdvResult => {
  const cleanCount = window.filter(({ correct, strokes }) => correct && strokes === 1).length;
  const repeatCount = window.filter(({ correct, strokes }) => correct && strokes === 2).length;
  const hesitatedCount = window.filter(({ correct, strokes }) => correct && strokes > 2).length;
  const wrongCount = window.filter(({ correct }) => !correct).length;
  return {
    canAdvance: cleanCount >= NEED_CLEAN_STRIKES && hesitatedCount === 0 && wrongCount === 0,
    canRegress: window.length === SEQUENCE_LENGTH && wrongCount >= NEED_WRONG_TO_REGRESS,
    cleanCount,
    repeatCount,
    hesitatedCount,
    wrongCount,
    thirdPc: (rootPc + (isMajor ? 4 : 3)) % 12,
  };
};
