// Optional chaining (?.) + nullish coalescing (??) + Object.freeze.
// After: direct null-narrowed clamping without intermediate frozen record.
interface Bounds {
  lo: number;
  hi: number;
}

export function clampValue(
  value: number,
  defaultHi: number,
  bounds: Bounds | null,
): number {
  const lo = bounds !== null ? bounds.lo : 0;
  const hi = bounds !== null ? bounds.hi : defaultHi;
  return Math.min(hi, Math.max(lo, value));
}
