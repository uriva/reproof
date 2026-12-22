// Rule 006: nested if inside for-of vs inverted condition + continue (from migrateLegacyChordStats).
interface Stat {
  correct: number;
  total: number;
}

export function sumValidCorrect(stats: Stat[]): number {
  let acc = 0;
  for (const s of stats) {
    if (s.total > 0) {
      acc += s.correct;
    }
  }
  return acc;
}
