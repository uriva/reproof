export interface NullableOpts {
  x: number | null | undefined;
}

export function resolveValue(opts: NullableOpts): number | null {
  return opts.x ?? 0;
}
