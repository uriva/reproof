export function approxEq(
  x: string,
  y: string,
  normalize: (s: string) => string,
  len: (s: string) => number,
  thresholdOf: (shorter: string) => number,
  fuzzyNonempty: (
    longer: string,
    shorter: string,
    threshold: number,
  ) => boolean,
): boolean {
  const xSimple = normalize(x);
  const ySimple = normalize(y);
  const longer = len(xSimple) >= len(ySimple) ? xSimple : ySimple;
  const shorter = len(xSimple) >= len(ySimple) ? ySimple : xSimple;
  return fuzzyNonempty(longer, shorter, thresholdOf(shorter));
}
