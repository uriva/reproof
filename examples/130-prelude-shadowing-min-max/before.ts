// Parameter and local variable names colliding with Lean prelude identifiers
// (`min`, `max`, `decide`, `not`, `abs`) alongside Math.min / Math.max / Math.abs.
export function clampBounds(
  value: number,
  min: number,
  max: number,
  not: boolean,
): number {
  const abs = Math.abs(value);
  const decide = not ? -abs : value;
  return Math.max(min, Math.min(max, decide));
}
