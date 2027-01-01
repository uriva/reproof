export interface LimitOpts {
  limit?: number;
}

export function getLimit(opts: LimitOpts): number {
  const { limit = 1 } = opts;
  return limit;
}
