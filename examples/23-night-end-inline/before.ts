// Hermetic kernel for inlining the single-use nightEnd constant in time-utils.
// hourInMs and ms (milliseconds since start of day, as computed by
// msFromNightStart's pipe stage) are universally quantified, so the proof
// covers the real temporal computation as an instance. The extraction models
// gamla's smaller(nightDuration) as the JS comparison (< nightDuration),
// verified against the installed gamla: smaller(10)(x) === x < 10.
export function isNight(hourInMs: number, ms: number): boolean {
  const nightStart = 21 * hourInMs;
  const nightEnd = 5 * hourInMs;
  const nightDuration = nightEnd + hourInMs * 24 - nightStart;
  const sinceNightStart = ms > nightStart
    ? ms - nightStart
    : ms + (24 * hourInMs - nightStart);
  return sinceNightStart < nightDuration;
}
