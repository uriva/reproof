export function classifySafeValue(x: number | undefined): number {
  if (Number.isSafeInteger(x)) {
    return x;
  }
  return x ?? -1;
}
