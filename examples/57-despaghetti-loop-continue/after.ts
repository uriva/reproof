interface Stat {
  correct: number;
  total: number;
}

export function sumValidCorrect(stats: Stat[]): number {
  let acc = 0;
  for (const s of stats) {
    if (s.total <= 0) continue;
    acc += s.correct;
  }
  return acc;
}
