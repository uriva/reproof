// Hermetic kernel for the gamla `range` CPU rewrite (uriva/gamlajs,
// src/array.ts). The new implementation preallocates
//   count = end > start ? ceil(end - start) : 0
//   result = new Array(count); for (let i = 0; i < count; i++)
//     result[i] = start + i;
// For a two-element range unrolled, the stored values are the `after`
// body. Stated assumptions: finite numeric start/end per the signature
// (fractional bounds: ceil count and start+i values reproduce the old
// i<end loop exactly for numbers; NaN bounds give count 0, as the old
// loop condition did). Infinite end previously looped forever
// allocating; preallocation now throws RangeError at Array(count) --
// flagged deviation. Non-number runtime bounds (string/object
// coercions inside the old loop comparisons) are outside the numeric
// contract and not modelled.
export function twoFrom(a: number): number[] {
  const x0 = a + 0;
  const x1 = a + 1;
  return [x0, x1];
}
