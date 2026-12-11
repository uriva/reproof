// Hermetic kernel for the prompt2bot geo.ts LOC rewrite
// (uriva/prompt2bot, server/src/geo.ts `extractGeometry`). The new
// code factors the nested-map expression into one helper used by
// both the LineString branch and each Polygon ring:
//   const parseCoords = (coords: string): number[][] =>
//     map((coord: string) => map((part: string) => Number(part))(
//       coord.split(",")))(coords.split(/\s+/));
// The kernel theorem is helper unfolding (rfl); the load-bearing
// correspondence is textual identity of the split/map structure at
// both call sites, stated here and differentially verified in
// prompt2bot over a string corpus (empty, whitespace-only, missing
// components, extra components, hex/exponent Number forms):
// - Inner conversion arity: old `.map(Number)` passes (value,
//   index, array); new `(part) => Number(part)` passes one argument.
//   Number ignores extra arguments, so results agree for every
//   string (JS semantics, verified by execution in the differential).
// - LineString call site keeps the old non-empty trimmed guard
//   (`if (lineCoords)`), so parseCoords never sees "" there.
// - Polygon rings keep the old null rule: the old
//   `ring.textContent?.trim()?.split(...) || []` yields [] exactly
//   when textContent is null/undefined; new code tests
//   `text == null ? [] : parseCoords(text.trim())`, and "" parses
//   to [[0]] (Number("") === 0) on both sides.
// - The Point branch is deliberately NOT routed through
//   parseCoords: it keeps the old `coords.split(",").map(Number)`
//   over the whole string. Routing it through whitespace splitting
//   would change malformed inputs (e.g. "10,20 30,40": old lat is
//   Number("20 30") = NaN; whitespace-first parsing gives 20) --
//   audited and preserved verbatim. String splitting itself is
//   outside the subset and identical textually on both sides.
export function parseCoords(
  tokens: string[][],
  num: (s: string) => number,
): number[][] {
  return tokens.map((parts: string[]) => parts.map((t: string) => num(t)));
}

export function parseLine(
  tokens: string[][],
  num: (s: string) => number,
): number[][] {
  return parseCoords(tokens, num);
}
