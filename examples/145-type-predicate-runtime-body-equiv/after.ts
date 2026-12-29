export function countMatching(keys: string[], values: string[], target: string, limit: number): number {
  let count = 0;
  for (let i = 0; i < keys.length; i++) {
    const cur = values[i];
    if (cur !== undefined && cur === target && limit > 0) {
      count += 1;
    }
  }
  return count;
}
