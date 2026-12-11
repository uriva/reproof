// Hermetic kernel for the prompt2bot geo.ts LOC rewrite
// (uriva/prompt2bot, server/src/geo.ts `extractGeometry`). The old
// LineString branch (and, per ring, the Polygon branch) parses
// coordinate text as
//   text.split(/\s+/).map((c) => {
//     const [lng, lat] = c.split(",").map(Number);
//     return [lng, lat];
//   })
// i.e. each coordinate is destructured to exactly two components
// (extra components dropped; a missing component is undefined in
// JS). The kernel abstracts the already-split structure: `tokens`
// is the list of per-coordinate comma-part lists (the two split
// levels, textually retained in the real code at both sites),
// `num` universally quantifies the Number conversion, and parts[0]
// / parts[1] are the destructured components (subset list indexing
// defaults out-of-range reads to 0; the real undefined for a
// missing component is identical-by-construction on both sides and
// differentially verified in prompt2bot). The `before` body is
// that nested-map expression.
export function parseLine(
  tokens: string[][],
  num: (s: string) => number,
): number[][] {
  return tokens.map((parts: string[]) => [num(parts[0]), num(parts[1])]);
}
