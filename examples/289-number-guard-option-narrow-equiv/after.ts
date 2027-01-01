export function normalizePageOffset(
  offset: number | undefined,
  delta: number | undefined,
  fallback: number,
  bonus: boolean,
): number {
  const validOffset = Number.isSafeInteger(offset) && offset >= 0;
  if (!validOffset) {
    return fallback;
  }
  const safeBase = Number.isSafeInteger(offset) ? offset : fallback;
  const step = Number.isFinite(delta) && delta > 0 ? delta : bonus ? 1 : 0;
  return safeBase + step;
}
