export function findStep(start: number, limit: number, step: number): number {
  let cur = start;
  while (cur < limit) {
    cur += step;
  }
  return cur;
}
