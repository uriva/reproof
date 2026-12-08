export function isNight(hourInMs: number, ms: number): boolean {
  const nightStart = 21 * hourInMs;
  const nightDuration = 5 * hourInMs + hourInMs * 24 - nightStart;
  const sinceNightStart = ms > nightStart
    ? ms - nightStart
    : ms + (24 * hourInMs - nightStart);
  return sinceNightStart < nightDuration;
}
