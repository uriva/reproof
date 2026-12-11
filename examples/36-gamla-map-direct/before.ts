// Hermetic kernel for the gamla `map` CPU rewrite (uriva/gamlajs,
// src/map.ts). The old implementation pushes f(x) per element in a
// for-of loop, then returns the collected results (or Promise.all of
// them if any result is a gamla promise -- the promise branch is
// outside this pure kernel). The synchronous collection is List.map
// with the eta-expanded lambda below, f universally quantified.
export function mapped(xs: number[], f: (x: number) => number): number[] {
  return xs.map((x: number) => f(x));
}
