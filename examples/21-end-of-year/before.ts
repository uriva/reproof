// Hermetic kernel for the endOfYear dedup in time-utils.
// tzStrOf models tzToString, yearOf models temporalDate(tz, ts).year, and
// fromEpoch models Temporal.ZonedDateTime.from({...}).epochMilliseconds with
// every field explicit. The old object omits hour/minute/second/nanosecond;
// Temporal defaults omitted time fields to 0, and that defaulting is the
// kernel-extraction assumption (visible as the trailing 0 fields in `before`).
// humanTimeToTimestamp passes hour/minute explicitly (0, 0 here) and likewise
// omits second/nanosecond (default 0). Both functions are quantified over
// ALL tzStrOf/yearOf/fromEpoch, so the proof covers the real Temporal ones.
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
  return fromEpoch(tzStrOf(tz), yearOf(timestamp) + 1, 1, 1, 0, 0, 0, 0);
}
