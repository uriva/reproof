export function scanMatrix(rows: number[][]): number | undefined {
  for (const row of rows) {
    for (const v of row) {
      if (v < 0) {
        return undefined;
      }
      if (v > 0) {
        return v;
      }
    }
  }
  return undefined;
}
