// Hermetic kernel for the gamla `pipe` CPU rewrite (uriva/gamlajs,
// src/composition.ts). The old implementation folded the stage list with
// the generic `reduce` helper: reduce((v, f) => f(v), () => fs[0](...x))
// (fs.slice(1)) -- i.e. each stage applied to the previous stage's result,
// left to right. For three synchronous stages that fold is the nested
// application below, with the stages and the input universally quantified.
export function pipe3(x: number, f: (x: number) => number, g: (x: number) => number, h: (x: number) => number): number {
  return h(g(f(x)));
}
