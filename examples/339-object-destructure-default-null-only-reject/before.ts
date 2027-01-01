export interface NullOnlyOpts {
  x: number | null;
}

export function getOrDefault(opts: NullOnlyOpts): number | null {
  const { x = 0 } = opts;
  return x;
}
