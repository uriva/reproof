export function deltaLast(
  desiredDayOfWeek: number,
  dayOfWeek: number,
): number {
  return desiredDayOfWeek >= dayOfWeek
    ? -7 + desiredDayOfWeek - dayOfWeek
    : desiredDayOfWeek - dayOfWeek;
}
