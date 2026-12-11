// Hermetic kernel for the gamla `zip` CPU rewrite (uriva/gamlajs,
// src/array.ts). The old implementation is
//   range(0, Math.min(...args.map(length))).map(i => args.map(arr => arr[i]))
// i.e. row i collects element i from every argument array. For two
// 2-row inputs that spec is the `before` body below (`n` is the shared
// row count; the kernel assumes the equal-length, >= 2 rows case).
export function zipped(a: number[], b: number[]): number[][] {
  const n = a.length < b.length ? a.length : b.length;
  const r0 = [a[0], b[0]];
  const r1 = [a[1], b[1]];
  return [r0, r1];
}
