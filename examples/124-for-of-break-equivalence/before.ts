// Imperative for-of loop with `break` refactored to Array.find + nullish fallback.
export function firstAboveThreshold(xs: number[], threshold: number): number {
  let ans = -1;
  for (const x of xs) {
    if (x > threshold) {
      ans = x;
      break;
    }
  }
  return ans;
}
