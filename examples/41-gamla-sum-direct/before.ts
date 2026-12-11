// Hermetic kernel for the gamla `sum` CPU rewrite (uriva/gamlajs,
// src/math.ts). The old implementation is
//   reduce((a, b) => a + b, () => 0)
// i.e. a left fold of `+` seeded with 0. For two elements that fold is
// the `before` body (associativity of the seed is the caller's concern
// in the kernel; a and b are universally quantified), which is the
// same value the seeded loop computes step by step.
export function total2(a: number, b: number): number {
  return a + b;
}
