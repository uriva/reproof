export function computeRollingPoints(
  events: string,
  rollingOf: (events: string, window: number) => string[],
): string[] {
  return rollingOf(events, 8);
}

export function rollingReuse(
  events: string,
  rollingOf: (events: string, window: number) => string[],
): string[] {
  return computeRollingPoints(events, rollingOf);
}
