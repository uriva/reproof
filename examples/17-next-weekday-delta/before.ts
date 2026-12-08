export function deltaNext(
  desiredDayOfWeek: number,
  dayOfWeek: number,
): number {
  return desiredDayOfWeek >= dayOfWeek
    ? desiredDayOfWeek - dayOfWeek
    : 7 - dayOfWeek + desiredDayOfWeek;
}
