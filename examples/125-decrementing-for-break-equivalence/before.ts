// Unifying duplicated backward (`i--`) and forward (`i++`) loops with `break`.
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
  if (fromEnd) {
    for (let i = endIndex - 1; i >= startIndex; i--) {
      const bucket = buckets[i];
      if (bucket) {
        total -= bucket.length;
      }
      removed++;
      if (total <= maxTotal) break;
    }
  } else {
    for (let i = startIndex; i < endIndex; i++) {
      const bucket = buckets[i];
      if (bucket) {
        total -= bucket.length;
      }
      removed++;
      if (total <= maxTotal) break;
    }
  }
  return { total, removed };
}
