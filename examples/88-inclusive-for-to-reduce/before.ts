// Inclusive for (let c = 1; c <= count; c++) with continue -> functional reduce.
// Before: imperative 1..count loop skipping invalid candidates with continue.
export function bestColumnCount(
  count: number,
  isValid: (cols: number) => boolean,
  scoreOf: (cols: number) => number,
): number {
  let bestCols = 1;
  let bestScore = 0;
  for (let cols = 1; cols <= count; cols++) {
    if (!isValid(cols)) continue;
    const score = scoreOf(cols);
    if (score > bestScore) {
      bestCols = cols;
      bestScore = score;
    }
  }
  return bestCols;
}
