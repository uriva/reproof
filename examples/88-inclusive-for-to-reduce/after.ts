// Inclusive for (let c = 1; c <= count; c++) with continue -> functional reduce.
// After: pure 1..count range pipeline with .filter() and .reduce().
interface BestState {
  cols: number;
  score: number;
}

function range1(n: number): number[] {
  const out: number[] = [];
  for (let i = 1; i <= n; i++) out.push(i);
  return out;
}

export function bestColumnCount(
  count: number,
  isValid: (cols: number) => boolean,
  scoreOf: (cols: number) => number,
): number {
  const initial: BestState = { cols: 1, score: 0 };
  const best = range1(count)
    .filter(isValid)
    .reduce(
      (acc, cols) => {
        const score = scoreOf(cols);
        return score > acc.score ? { cols, score } : acc;
      },
      initial,
    );
  return best.cols;
}
