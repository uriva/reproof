export function keep(xs: number[], pred: (x: number) => boolean): number[] {
  const result: number[] = [];
  for (const x of xs) {
    if (pred(x)) {
      result.push(x);
    }
  }
  return result;
}
