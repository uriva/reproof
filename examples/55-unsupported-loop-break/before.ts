// Loops with `break` must be rejected loudly (exit 1), never mistranslated.
export function firstPos(xs: number[]): number {
  let ans = 0;
  for (const x of xs) {
    if (x > 0) {
      ans = x;
      break;
    }
  }
  return ans;
}
