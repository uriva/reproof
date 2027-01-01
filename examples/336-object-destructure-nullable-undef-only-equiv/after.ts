export interface NullableOpts {
  x?: number | null;
}

export function resolveValue(opts: NullableOpts): number | null {
  return opts.x === undefined ? 10 : opts.x;
}
