export function sumWithSideEffect(xs: number[]): number {
  let count = 0;
  const total = xs.reduce((acc: number, x: number) => {
    count = count + 1;
    return acc + x;
  }, 0);
  return total + count;
}
