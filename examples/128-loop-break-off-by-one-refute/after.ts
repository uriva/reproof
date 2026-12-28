export function lastIndexMatching(xs: number[], target: number): number {
  let found = -1;
  for (let i = xs.length - 1; i > 0; i--) {
    if (xs[i] === target) {
      found = i;
      break;
    }
  }
  return found;
}
