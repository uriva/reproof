export function humanTimeToTimestamp(
  tz: number,
  year: number,
  month: number,
  day: number,
  hour: number,
  minute: number,
  tzStrOf: (tz: number) => string,
  fromEpoch: (
    tzStr: string,
    year: number,
    month: number,
    day: number,
    hour: number,
    minute: number,
    second: number,
    nanosecond: number,
  ) => number,
): number {
  return fromEpoch(tzStrOf(tz), year, month, day, hour, minute, 0, 0);
}

export function endOfYear(
  tz: number,
  timestamp: number,
  tzStrOf: (tz: number) => string,
  yearOf: (timestamp: number) => number,
  fromEpoch: (
    tzStr: string,
    year: number,
    month: number,
    day: number,
    hour: number,
    minute: number,
    second: number,
    nanosecond: number,
  ) => number,
): number {
  return humanTimeToTimestamp(
    tz, yearOf(timestamp) + 1, 1, 1, 0, 0, tzStrOf, fromEpoch,
  );
}
