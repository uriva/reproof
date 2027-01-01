export interface NullableOpts {
  x?: number | null;
}

export function resolveValue(opts: NullableOpts): number | null {
  const { x = 10 } = opts;
  return x;
}
