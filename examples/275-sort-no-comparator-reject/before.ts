// Unsupported: 0-arg .sort() coerces elements to UTF-16 strings in JS.
export function sortNums(xs: readonly number[]): number[] {
  return [...xs].sort();
}
