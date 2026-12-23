// Upper-midpoint equivalence: overflow-safe floor form.
export function midpoint(low: number, high: number): number {
  return low + Math.floor((high - low + 1) / 2);
}
