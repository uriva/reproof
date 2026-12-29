export let DEFAULT_PREFIX = "ITEM:";

export function pickScore<T extends { score: number }>(entry: T): number {
  return entry.score;
}

export const readScore = pickScore;
