// Verifies lexicographic string ordering (<, <=) and single-arg .split(sep).
export function compareAndFormat(a: string, b: string, sep: string): string {
  if (a < b) {
    return a.split(sep).join("|");
  }
  if (a <= b) {
    return a.split(sep).join("-");
  }
  return b.split(sep).join("|");
}
