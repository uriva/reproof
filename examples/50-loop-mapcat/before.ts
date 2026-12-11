// Real arbitrary-length `mapCat`: map + O(n^2) concat reduce vs two-phase collect + flatten loops.
export function mapCat(xs: number[], f: (x: number) => number[]): number[] {
  return xs.map(f).reduce((a: number[], b: number[]) => a.concat(b), [] as number[]);
}
