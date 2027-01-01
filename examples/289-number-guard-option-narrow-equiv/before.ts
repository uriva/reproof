export function normalizePageOffset(
  offset: number | undefined,
  delta: number | undefined,
  fallback: number,
  bonus: boolean,
): number {
  if (!Number.isSafeInteger(offset) || offset < 0) {
    return Number(fallback);
  }
  const base = Number(offset);
  if (Number.isFinite(delta) && delta > 0) {
    return base + Number(delta);
  }
  return base + Number(bonus);
}
