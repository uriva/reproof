export interface NullOnlyOpts {
  x: number | null;
}

export function getOrDefault(opts: NullOnlyOpts): number | null {
  const { x = 1 } = opts;
  return x;
}
