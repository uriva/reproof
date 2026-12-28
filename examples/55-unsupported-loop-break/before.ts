// Labeled `break` inside loops must be rejected loudly (exit 1), never mistranslated.
export function firstPos(xs: number[]): number {
  let ans = 0;
  outer: for (const x of xs) {
    if (x > 0) {
      ans = x;
      break outer;
    }
  }
  return ans;
}
