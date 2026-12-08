export function countBy(
  countEntries: (elements: string[]) => [string, number][],
  elements: string[],
): [string, number][] {
  return countEntries(elements);
}

export function trio(
  countEntries: (elements: string[]) => [string, number][],
  elements: string[],
  n: number,
  pickMax: (entries: [string, number][]) => string,
  keysAbove: (entries: [string, number][], n: number) => string[],
  topKeys: (entries: [string, number][], n: number) => string[],
): [string, string[], string[]] {
  const entries = countBy(countEntries, elements);
  return [pickMax(entries), keysAbove(entries, n), topKeys(entries, n)];
}
