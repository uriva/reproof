function hasPos(xs: number[]): boolean {
  for (const x of xs) {
    if (x > 0) return true;
  }
  return false;
}

function allNonNeg(xs: number[]): boolean {
  for (const x of xs) {
    if (x < 0) return false;
  }
  return true;
}

function firstLarge(xs: number[]): number {
  for (const x of xs) {
    if (x > 10) return x;
  }
  return -1;
}

function doubledPos(xs: number[]): number[] {
  const out: number[] = [];
  for (const x of xs) {
    if (x <= 0) continue;
    out.push(x * 2);
  }
  return out;
}

export function summarize(xs: number[]): number {
  return (hasPos(xs) ? 1 : 0) + (allNonNeg(xs) ? 10 : 0) + firstLarge(xs) + doubledPos(xs).length;
}
