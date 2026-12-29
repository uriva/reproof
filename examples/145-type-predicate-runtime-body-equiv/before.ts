const isUndefined = (v: unknown): v is undefined => typeof v === "undefined";
const isPositiveScore = (n: number): n is number => n > 0;

export function countMatching(keys: string[], values: string[], target: string, limit: number): number {
  let count = 0;
  for (let i = 0; i < keys.length; i++) {
    const cur = values[i];
    if (isUndefined(cur)) {
      continue;
    }
    if (cur === target && isPositiveScore(limit)) {
      count += 1;
    }
  }
  return count;
}
