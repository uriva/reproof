export function dayStart(
  tz: number,
  ts: number,
  startOfDay: (tz: number, ts: number) => number,
): number {
  return startOfDay(tz, ts);
}

export function dayStarts(
  tz: number,
  timestamp: number,
  hourInMs: number,
  dateTs: number,
  contextTz: () => number,
  startOfDay: (tz: number, ts: number) => number,
): number[] {
  return [
    dayStart(tz, timestamp + 24 * hourInMs, startOfDay),
    dayStart(contextTz(), dateTs, startOfDay),
  ];
}
