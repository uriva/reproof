// Destructuring non-tuple string[][] elements inside a for-of loop.
export function formatPairs(rows: string[][]): string[] {
  const out: string[] = [];
  for (const [key, value] of rows) {
    out.push(key + "=" + value);
  }
  return out;
}
