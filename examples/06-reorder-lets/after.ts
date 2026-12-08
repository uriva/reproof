// Pure refactor: independent lets reordered, addition commuted.
export function combine(x: number, y: number): number {
  const b = y * 2;
  const a = x + 1;
  return b + a;
}
