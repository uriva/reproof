export function belowTen(x: string | null): boolean {
  const y: string | undefined = x === null ? undefined : x;
  return +y < 10;
}
