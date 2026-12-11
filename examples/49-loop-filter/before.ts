// Real arbitrary-length `filter`: pair-map + filter + head vs single-pass push loop.
export function keep(xs: number[], pred: (x: number) => boolean): number[] {
  return xs
    .map((x) => [x, pred(x)] as [number, boolean])
    .filter((p) => p[1])
    .map((p) => p[0]);
}
