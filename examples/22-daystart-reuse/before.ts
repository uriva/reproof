// Hermetic kernel for reusing dayStart in time-utils (Diff 6).
// startOfDay models (tz, ts) => temporalDate(tz, ts).startOfDay().epochMilliseconds,
// which is exactly the body of dayStart in the target file. contextTz models
// contextTimezone and dateTs models date.getTime(). All three are universally
// quantified, so the proof holds for the real functions as instances.
export function dayStarts(
  tz: number,
  timestamp: number,
  hourInMs: number,
  dateTs: number,
  contextTz: () => number,
  startOfDay: (tz: number, ts: number) => number,
): number[] {
  return [
    startOfDay(tz, timestamp + 24 * hourInMs),
    startOfDay(contextTz(), dateTs),
  ];
}
