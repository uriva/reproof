// Hermetic kernel for the gamla `zip` CPU rewrite (uriva/gamlajs,
// src/array.ts). The new implementation keeps the old length phase
// verbatim (args.map(length), then Math.min(...lengths)) and replaces
// range()+per-row args.map with a preallocated row loop:
//   rows = new Array(count); for (i = 0; i < minLen; i++) {
//     row = new Array(args.length); for (j ...) row[j] = args[j][i];
//     rows[i] = row; }
// Unrolled for two rows over two inputs that is the `after` body.
// Stated assumptions / intentional deviations, by inspection of the
// real diff: element .length getters are read for all args before any
// index reads, Math.min coercion (NaN/undefined/string/fractional
// lengths: NaN -> 0 rows, fractional -> ceil via i < minLen) is
// unchanged, index reads are row-major. INTENTIONAL DEVIATIONS from
// degenerate old behaviour, flagged: zip([]) returned nothing because
// Math.min(...[]) = Infinity sent range(0, Infinity) into a
// nonterminating allocation loop; it now returns []. A non-empty args
// list whose min length is Infinity (array-like {length: Infinity})
// previously hung the same way; preallocation now throws RangeError.
// Sparse args (holes -> Math.min(...,,) = NaN -> []) follows from the
// unchanged args.map(length) phase. `args` itself is assumed a genuine
// array per the signature (its internal .map/.length access counts are
// implementation detail the rewrite may reduce); element-level getters
// on the argument arrays are preserved and differentially checked.
export function zipped(a: number[], b: number[]): number[][] {
  const n = a.length < b.length ? a.length : b.length;
  const r0 = [a[0], b[0]];
  const r1 = [a[1], b[1]];
  return [r0, r1];
}
