// Unsupported boundary: `finally` cleanup blocks are rejected loudly.
export function withCleanup(n: number): number {
  let out = n;
  try {
    if (n < 0) {
      throw new RangeError("negative");
    }
    out = n + 1;
  } catch {
    out = 0;
  } finally {
    out += 1;
  }
  return out;
}
