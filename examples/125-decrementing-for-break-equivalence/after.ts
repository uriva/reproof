export function trimBuckets(
  buckets: Array<string[]>,
  initialTotal: number,
  startIndex: number,
  endIndex: number,
  maxTotal: number,
  fromEnd: boolean,
): { total: number; removed: number } {
  let total = initialTotal;
  let removed = 0;
  const count = endIndex - startIndex;
  for (let step = 0; step < count; step++) {
    const i = fromEnd ? endIndex - 1 - step : startIndex + step;
    const bucket = buckets[i];
    if (bucket) {
      total -= bucket.length;
    }
    removed++;
    if (total <= maxTotal) break;
  }
  return { total, removed };
}
