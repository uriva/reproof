export interface QueryOpts {
  offset?: number;
  limit?: number;
  tag?: string;
}

export function formatQuery(opts: QueryOpts): string {
  const offset = opts.offset ?? 0;
  const limit = opts.limit ?? 10;
  const label = opts.tag ?? "all";
  return label + ":" + String(offset) + ":" + String(limit);
}
