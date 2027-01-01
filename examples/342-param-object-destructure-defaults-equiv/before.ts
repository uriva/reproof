export interface QueryOpts {
  offset?: number;
  limit?: number;
  tag?: string;
}

export function formatQuery({ offset = 0, limit = 10, tag: label = "all" }: QueryOpts): string {
  return label + ":" + String(offset) + ":" + String(limit);
}
