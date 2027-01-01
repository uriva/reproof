export interface LimitOpts {
  limit?: number;
}

export function getLimit(opts: LimitOpts): number {
  const { limit = 0 } = opts;
  return limit;
}
