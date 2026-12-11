// Hermetic kernel for the gamla `repeat` CPU rewrite (uriva/gamlajs,
// src/matrix.ts). The new implementation preallocates
//   count = Number(times) > 0 ? ceil(Number(times)) : 0
//   result = new Array(count); for (let i = 0; i < count; i++)
//     result[i] = element;
// For times = 2 unrolled, the stored values are the `after` body (the
// preallocation itself is not expressible in the subset and is the
// optimisation, not a semantic choice). Stated assumptions: numeric
// times per the signature (fractional -> ceil count, matching the old
// i<times loop values; NaN/non-positive -> 0). Infinite/huge counts
// throw RangeError from the Array constructor instead of looping
// forever allocating (flagged deviation, as zip/range). Non-number
// runtime times are coerced once via Number() here, where the old loop
// coerced per comparison -- results agree for values Number() and
// relational comparison handle alike (incl. BigInt, Symbol throws).
export function twice(e: number): number[] {
  const r0 = e;
  const r1 = e;
  return [r0, r1];
}
