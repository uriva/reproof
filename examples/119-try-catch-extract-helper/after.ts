// Extracted throwing helper and simplified direct-return try/catch.
function validatePositive(raw: number): number {
  if (raw <= 0) {
    throw new RangeError("count must be positive");
  }
  return raw * 2;
}

export function loadOrFallback(raw: number, fallback: string): string {
  try {
    return "ok:" + String(validatePositive(raw));
  } catch (err) {
    const message = err instanceof Error ? err.message : fallback;
    return "err:" + message;
  }
}
