export function mapCat(xs: number[], f: (x: number) => number[]): number[] {
  const mapped: number[][] = [];
  for (const x of xs) {
    mapped.push(f(x));
  }
  const result: number[] = [];
  for (const chunk of mapped) {
    for (const el of chunk) {
      result.push(el);
    }
  }
  return result;
}
