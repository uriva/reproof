export function shiftedWeekday(
  adjust: (delta: number) => number,
  desiredDayOfWeek: number,
  timestamp: number,
  dowOf: (timestamp: number) => number,
  dayStart: (timestamp: number) => number,
): number {
  const dayOfWeek = dowOf(timestamp);
  const delta = desiredDayOfWeek - dayOfWeek;
  return dayStart(timestamp + 86400000 * adjust(delta));
}

export function weekdays(
  desiredDayOfWeek: number,
  timestamp: number,
  dowOf: (timestamp: number) => number,
  dayStart: (timestamp: number) => number,
): number[] {
  return [
    shiftedWeekday((delta: number) => delta >= 0 ? delta : delta + 7, desiredDayOfWeek, timestamp, dowOf, dayStart),
    shiftedWeekday((delta: number) => delta >= 0 ? delta - 7 : delta, desiredDayOfWeek, timestamp, dowOf, dayStart),
  ];
}
