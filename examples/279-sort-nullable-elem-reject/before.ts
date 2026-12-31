// Unsupported: JS moves `undefined` elements to the end without calling the comparator.
export function sortNullable(xs: readonly (number | undefined)[]): (number | undefined)[] {
  return [...xs].sort((a, b) => (a ?? 0) - (b ?? 0));
}
