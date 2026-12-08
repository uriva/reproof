export function deltaLast(
  desiredDayOfWeek: number,
  dayOfWeek: number,
): number {
  const delta = desiredDayOfWeek - dayOfWeek;
  return delta >= 0 ? delta - 7 : delta;
}
