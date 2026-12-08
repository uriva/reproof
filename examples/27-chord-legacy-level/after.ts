export function legacyLevel(
  candidates: number[],
  levelOf: (count: number) => number,
  maxOf: (counts: number[]) => number,
  clamp: (level: number) => number,
): [number, boolean] {
  return candidates.length > 0
    ? [clamp(maxOf(candidates.map(levelOf))), true]
    : [0, false];
}

export function legacyLevels(
  candidates: number[],
  levelOf: (count: number) => number,
  maxOf: (counts: number[]) => number,
  clamp: (level: number) => number,
): [number, boolean, number, boolean] {
  const r = legacyLevel(candidates, levelOf, maxOf, clamp);
  return [r[1] ? r[0] : 1, r[1], r[0], r[1]];
}
