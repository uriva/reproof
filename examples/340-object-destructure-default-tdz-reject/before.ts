export interface PairOpts {
  a?: number;
  b?: number;
}

export function pairSum(opts: PairOpts): number {
  const b = 10;
  const { a = b, b = 1 } = opts;
  return a + b;
}
