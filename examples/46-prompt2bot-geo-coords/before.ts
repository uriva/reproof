// Hermetic kernel for the prompt2bot geo.ts LOC rewrite
// (uriva/prompt2bot, server/src/geo.ts `extractGeometry`). The old
// LineString branch (and, per ring, the Polygon branch) parses
// coordinate text as
//   text.split(/\s+/).map((c) => c.split(",").map(Number))
// The kernel abstracts the already-split structure: `tokens` is the
// list of per-coordinate comma-part lists (the two split levels,
// textually retained in the real code at both sites), and `num`
// universally quantifies the Number conversion. The `before` body
// is that nested-map expression.
export function parseLine(
  tokens: string[][],
  num: (s: string) => number,
): number[][] {
  return tokens.map((parts: string[]) => parts.map((t: string) => num(t)));
}
