// Hermetic kernel for the nextWeekday/lastWeekday dedup in time-utils.
// temporalDate(...).dayOfWeek is modelled by dowOf and dayStart by dayStart,
// both universally quantified: the proof must hold for EVERY such pair of
// functions, so it covers the real Temporal-based ones as instances.
export function weekdays(
  desiredDayOfWeek: number,
  timestamp: number,
  dowOf: (timestamp: number) => number,
  dayStart: (timestamp: number) => number,
): number[] {
  const dayOfWeek = dowOf(timestamp);
  return [
    dayStart(timestamp + 86400000 * (desiredDayOfWeek >= dayOfWeek
      ? desiredDayOfWeek - dayOfWeek
      : 7 - dayOfWeek + desiredDayOfWeek)),
    dayStart(timestamp + 86400000 * (desiredDayOfWeek >= dayOfWeek
      ? -7 + desiredDayOfWeek - dayOfWeek
      : desiredDayOfWeek - dayOfWeek)),
  ];
}
