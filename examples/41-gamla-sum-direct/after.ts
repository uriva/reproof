// Hermetic kernel for the gamla `sum` CPU rewrite (uriva/gamlajs,
// src/math.ts). The new implementation is a direct indexed loop
//   let total = 0; for (let i = 0; i < xs.length; i++) total += xs[i];
// i.e. exactly the old reduce fold's operation sequence, without the
// generic reduceHelper frame, per-element isPromise(accumulator) call
// and addition() call. Unrolled for two elements -- with consts, since
// mutation is outside the subset -- that is the `after` body.
// Stated assumptions: the loop performs the identical sequence of `+`
// operations in the identical left-to-right order (float association
// and coercions therefore match operationally; the kernel's Int model
// does not claim float facts), reading xs.length per iteration and
// xs[i] per element exactly as reduceHelper did (sparse holes read as
// undefined, non-array array-likes/strings follow the same indexed
// reads, null xs throws on .length). The accumulator after `0 + x` is
// always a primitive or the operation throws, so skipping the old
// per-step isPromise(acc) check changes nothing for unpolluted
// primitive prototypes; generic `reduce` itself is unchanged.
export function total2(a: number, b: number): number {
  const t0 = 0 + a;
  const t1 = t0 + b;
  return t1;
}
