// Upper-midpoint equivalence: Math.ceil((low + high) / 2) vs low + Math.floor((high - low + 1) / 2).
export function midpoint(low: number, high: number): number {
  return Math.ceil((low + high) / 2);
}
