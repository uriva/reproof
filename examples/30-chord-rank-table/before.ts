// Hermetic kernel for the RANK_TITLES table in chord-ear local-stats.
// getPlayerRankInfo chose title/badge from level with a descending
// if/else-if chain (24/19/15/12/8/5/3, default "Ear Novice"/"🌱"); the diff
// replaces it with a threshold table plus
// RANK_TITLES.find((entry) => level >= entry[0]) (the target writes the
// callback with destructuring, ([minLevel]) => ..., modelled here by index
// access entry[0], identically). Array.find is modelled by tsListFindD:
// first match in table order, else the element default (0, "", "") - the
// target's `rank ? ... : fallback` truthiness test is modelled by
// found[0] > 0, sound because every real threshold is >= 3 while the
// not-found default threshold is 0 (extraction assumption, stated).
// The table below is the target's RANK_TITLES verbatim, in the same order.
// The theorem is forall level : Int (stronger than the real level >= 1).
export function rankTitleBadge(level: number): string[] {
  if (level >= 24) {
    return ["Golden Ear Virtuoso", "👑"];
  } else if (level >= 19) {
    return ["Harmonic Master", "🧙‍♂️"];
  } else if (level >= 15) {
    return ["Studio Producer", "🎛️"];
  } else if (level >= 12) {
    return ["Fretboard Sleuth", "🎸"];
  } else if (level >= 8) {
    return ["Gigging Musician", "⚡"];
  } else if (level >= 5) {
    return ["Harmonic Scout", "🎯"];
  } else if (level >= 3) {
    return ["Acoustic Ear", "🎧"];
  }
  return ["Ear Novice", "🌱"];
}
