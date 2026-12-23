// Level 1+ class + getter elimination: plain module-scope function (no class, no getters).
interface Bounds {
  lo: number;
  hi: number;
}

export const nearest = (defaultHi: number, ext: Bounds | null, value: number): number => {
  const lo = ext !== null ? ext.lo : 0;
  const hi = ext !== null ? ext.hi : defaultHi;
  return Math.min(hi, Math.max(lo, value));
};
