export function isBoolVal(x: unknown): boolean {
  const b = x as boolean;
  return b === true || b === false;
}
