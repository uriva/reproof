export function packPair(a: number, b: number, c: number): [number, [number, number]] {
  return [a, [c, b]];
}
