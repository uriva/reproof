// Refactoring try/catch error handling: extract a throwing helper and replace
// mutable failed/value state with direct returns from try/catch.
export function loadOrFallback(raw: number, fallback: string): string {
  let failed = false;
  let value = "";
  let message = fallback;
  try {
    if (raw <= 0) {
      throw new RangeError("count must be positive");
    }
    value = "ok:" + String(raw * 2);
  } catch (err) {
    failed = true;
    if (err instanceof Error) {
      message = err.message;
    }
  }
  if (failed) {
    return "err:" + message;
  }
  return value;
}
