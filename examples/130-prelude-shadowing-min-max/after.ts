function clamp(value: number, min: number, max: number): number {
  return Math.max(min, Math.min(max, value));
}

export function clampBounds(
  value: number,
  min: number,
  max: number,
  not: boolean,
): number {
  const abs = Math.abs(value);
  const decide = not ? -abs : value;
  return clamp(decide, min, max);
}
