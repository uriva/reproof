// Unsupported: comparator mutates outer state.
export function sortAndCount(xs: readonly number[]): number {
  let calls = 0;
  [...xs].sort((a, b) => {
    calls++;
    return a - b;
  });
  return calls;
}
