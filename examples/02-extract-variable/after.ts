// Pure refactor: repeated expression extracted into a named local.
export function squarePlusOne(x: number): number {
  const t = x + 1;
  return t * t;
}
