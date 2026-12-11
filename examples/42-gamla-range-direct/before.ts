// Hermetic kernel for the gamla `range` CPU rewrite (uriva/gamlajs,
// src/array.ts). The old implementation is a push loop
//   result = []; for (let i = start; i < end; i++) result.push(i);
// For a two-element range that spec is the `before` body, start
// universally quantified.
export function twoFrom(a: number): number[] {
  return [a, a + 1];
}
