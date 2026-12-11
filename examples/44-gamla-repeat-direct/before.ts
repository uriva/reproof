// Hermetic kernel for the gamla `repeat` CPU rewrite (uriva/gamlajs,
// src/matrix.ts). The old implementation is a push loop
//   result = []; for (let i = 0; i < times; i++) result.push(element);
// For times = 2 that spec is the `before` body, element universally
// quantified.
export function twice(e: number): number[] {
  const r0 = e;
  const r1 = e;
  return [r0, r1];
}
