// Hermetic proof for chord-ear chords.ts & major-minor.ts: evaluateAdvancement + getQualityThirdPc.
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

export function evalAndThird(
  window: Attempt[],
  rootPc: number,
  isMajor: boolean,
): AdvResult {
  const cleanCount = window.filter((a) => a.correct && a.strokes === 1).length;
  const repeatCount = window.filter((a) => a.correct && a.strokes === 2).length;
  const hesitatedCount = window.filter((a) => a.correct && a.strokes > 2).length;
  const wrongCount = window.filter((a) => !a.correct).length;
  const canAdvance = cleanCount >= 7 && hesitatedCount === 0 && wrongCount === 0;
  const canRegress = window.length === 8 && wrongCount >= 4;
  const thirdPc = isMajor ? (rootPc + 4) % 12 : (rootPc + 3) % 12;
  return { canAdvance, canRegress, cleanCount, repeatCount, hesitatedCount, wrongCount, thirdPc };
}
