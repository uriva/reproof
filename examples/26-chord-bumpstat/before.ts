// Hermetic kernel for the bumpStat extraction in chord-ear local-stats.
// The {correct,total} map update existed inline at three sites in
// computeDerivedState (byProgression, chordStats, dailyMap), each reading
// map[key] ?? {correct: 0, total: 0} and writing back correct + (e.correct?1:0),
// total + 1. The kernel models a stat record as a two-number list
// [correct, total] and takes the resolved current stat (stored value or the
// ?? default, identical in both versions) as curCorrect/curTotal.
// Extraction assumptions, stated: the map/key selection and the loop context
// are the same before and after (same e.target/date keys in the same loop
// iteration), and the dailyMap site's literal field order {total, correct}
// vs bumpStat's {correct, total} is unobservable because both are read back
// by field name downstream (dailyStats mapping). The proof is forall
// curCorrect/curTotal/correct, so it covers every site instance.
export function bumpedStats(
  curCorrect: number,
  curTotal: number,
  correct: boolean,
): number[][] {
  const viaProgression = [curCorrect + (correct ? 1 : 0), curTotal + 1];
  const viaChord = [curCorrect + (correct ? 1 : 0), curTotal + 1];
  const viaDaily = [curCorrect + (correct ? 1 : 0), curTotal + 1];
  return [viaProgression, viaChord, viaDaily];
}
