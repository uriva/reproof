export function sortAndCount(xs: readonly number[]): number {
  let calls = 0;
  const copy = [...xs];
  copy.sort((a, b) => {
    calls += 1;
    return a - b;
  });
  return calls;
}
