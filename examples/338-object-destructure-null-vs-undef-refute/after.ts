export interface NullableOpts {
  x: number | null | undefined;
}

export function resolveValue(opts: NullableOpts): number | null {
  const { x = 0 } = opts;
  return x;
}
