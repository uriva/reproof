// Subtle off-by-one (`>= 0` vs `> 0`) in a decrementing `for` loop with `break` must be refuted.
export function lastIndexMatching(xs: number[], target: number): number {
  let found = -1;
  for (let i = xs.length - 1; i >= 0; i--) {
    if (xs[i] === target) {
      found = i;
      break;
    }
  }
  return found;
}
