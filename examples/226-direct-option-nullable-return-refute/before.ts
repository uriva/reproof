export function firstNonZero(a: number | undefined, b: number | undefined): number | undefined {
  const xs: (number | undefined)[] = [a, b];
  for (const x of xs) {
    if (x !== 0) {
      return x;
    }
  }
  return undefined;
}
