// Unsupported boundary: `finally` cleanup blocks are rejected loudly rather than
// silently dropped or approximated with axioms.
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
    out = out + 1;
  }
  return out;
}
