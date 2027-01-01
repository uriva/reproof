export function boundedCount(count: number | undefined, limit: number): number {
  if (count !== undefined && Number.isInteger(count) && count >= 0) {
    return count < limit ? count : limit;
  }
  return 0;
}
