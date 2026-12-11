// Real arbitrary-length `sum`: reduce fold vs direct indexed loop.
export function sum(xs: number[]): number {
  return xs.reduce((a, b) => a + b, 0);
}
