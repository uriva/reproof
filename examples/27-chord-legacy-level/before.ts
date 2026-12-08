// Hermetic kernel for the legacyLevel extraction in chord-ear local-stats.
// Both getProgress (old 3-track {rookie,gigging,studio} progress shape) and
// hydrateFromCloud contained the same migration: filter the three track
// counts to finite candidates, and if any remain take
// clampLevel(max(candidates.map(levelForUnlockedCount))). The kernel takes
// the already-filtered candidates list as input (its construction,
// [rookie, gigging, studio].filter(Number.isFinite), is textually identical
// in both versions and now lives inside legacyLevel in the target) and
// universally quantifies the three operations applied to it:
// levelForUnlockedCount, xs => Math.max(...xs), and clampLevel.
// The entry returns [getProgressLevel, hasLevel, hydrateValue, hydrateHas]:
// getProgress falls back to DEFAULT_PROGRESS.level (1) when there are no
// candidates, while hydrate leaves incomingLevel null; null is encoded as
// has=false (the value component is then the placeholder 0, produced
// identically on both sides). The proof covers every candidates list
// (including empty) and every such operation triple.
export function legacyLevels(
  candidates: number[],
  levelOf: (count: number) => number,
  maxOf: (counts: number[]) => number,
  clamp: (level: number) => number,
): [number, boolean, number, boolean] {
  const has = candidates.length > 0;
  const clamped = clamp(maxOf(candidates.map(levelOf)));
  return [has ? clamped : 1, has, has ? clamped : 0, has];
}
