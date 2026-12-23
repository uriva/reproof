// Optional chaining (?.) + nullish coalescing (??) + Object.freeze.
// Before: resolves optional bounds into a frozen record before clamping.
interface Bounds {
  lo: number;
  hi: number;
}

function resolveBounds(defaultHi: number, bounds: Bounds | null): Bounds {
  return Object.freeze({
    lo: bounds?.lo ?? 0,
    hi: bounds?.hi ?? defaultHi,
  });
}

export function clampValue(
  value: number,
  defaultHi: number,
  bounds: Bounds | null,
): number {
  const limits = resolveBounds(defaultHi, bounds);
  return Math.min(limits.hi, Math.max(limits.lo, value));
}
