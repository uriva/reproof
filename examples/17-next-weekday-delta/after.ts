export function deltaNext(
  desiredDayOfWeek: number,
  dayOfWeek: number,
): number {
  const delta = desiredDayOfWeek - dayOfWeek;
  return delta >= 0 ? delta : delta + 7;
}
