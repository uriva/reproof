export function boundedCount(count: number | undefined, limit: number): number {
  return Number.isInteger(count) && count >= 0 ? (count < limit ? count : limit) : 0;
}
