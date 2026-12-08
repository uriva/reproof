// Hermetic kernel for the rolling-accuracy delegation in chord-ear
// local-stats. computeDerivedState built rolling points inline in its event
// loop (window push/shift past WINDOW_SIZE = 8, windowCorrect count,
// Math.round percentages, Date label formatting, point fields); the diff
// deletes that block and delegates to computeRollingAccuracyPoints(events),
// whose windowSize parameter defaults to 8. rollingOf models that loop body
// as a universally quantified function of the event list and window size;
// the kernel proves the delegation with the same window (8) on both sides,
// for every rollingOf. Extraction assumptions, stated: the loop body moved
// verbatim (window maintenance, windowCorrect, both Math.round percentages,
// the date label, and all point fields are the identical code, verified by
// inspection of the diff); the inline overallAcc used correctCount/total,
// which the loop increments once per event before constructing each point,
// exactly the runningCorrect/(i+1) of the shared function; and for an empty
// history the shared function's early `[]` matches the inline loop producing
// no points. The float division and Date formatting live inside rollingOf,
// identical on both sides, hence abstracted rather than modelled.
export function rollingReuse(
  events: string,
  rollingOf: (events: string, window: number) => string[],
): string[] {
  return rollingOf(events, 8);
}
