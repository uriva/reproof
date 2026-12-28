export function firstPos(xs: number[]): number {
  let found = 0;
  outer: for (const x of xs) {
    if (x > 0) {
      found = x;
      break outer;
    }
  }
  return found;
}
