// Hermetic kernel for the prompt2bot geo.ts LOC rewrite
// (uriva/prompt2bot, server/src/geo.ts `extractGeometry`). The new
// code factors the nested-map expression into one helper used by
// both the LineString branch and each Polygon ring:
//   const parseCoords = (coords: string): number[][] =>
//     map((coord: string) => {
//       const [lng, lat] = coord.split(",").map(Number);
//       return [lng, lat];
//     })(coords.split(/\s+/));
// The kernel theorem is helper unfolding (rfl); the load-bearing
// correspondence is textual identity of the split/destructure
// structure at both call sites, stated here and differentially
// verified in prompt2bot over a crafted-KMZ corpus (extra/missing
// components, empty and whitespace-only coordinate text, hex/
// exponent Number forms -- old-vs-new outputs identical, including
// undefined for missing components):
// - Inner conversion arity: old `.map(Number)` passes (value,
//   index, array); the helper retains `.map(Number)` verbatim, so
//   no arity question arises in the real diff (the kernel's `num`
//   is the uniform per-token conversion on both sides).
// - LineString call site keeps the old non-empty trimmed guard
//   (`if (lineCoords)`), so parseCoords never sees "" there.
// - Polygon rings keep the old null rule: the old
//   `ring.textContent?.trim()?.split(...) || []` yields [] exactly
//   when textContent is null/undefined; new code tests
//   `text == null ? [] : parseCoords(text.trim())`, where "" (or
//   whitespace-only) text parses the single "" token to [0, undefined]
//   exactly as the old expression did (differentially verified).
// - The Point branch is deliberately NOT routed through
//   parseCoords: it keeps the old `coords.split(",").map(Number)`
//   over the whole string. Routing it through whitespace splitting
//   would change malformed inputs (e.g. "10,20 30,40": old lat is
//   Number("20 30") = NaN; whitespace-first parsing gives 20) --
//   audited and preserved verbatim (differentially verified).
//   String splitting itself is outside the subset and identical
//   textually on both sides.
export function parseCoords(
  tokens: string[][],
  num: (s: string) => number,
): number[][] {
  return tokens.map((parts: string[]) => [num(parts[0]), num(parts[1])]);
}

export function parseLine(
  tokens: string[][],
  num: (s: string) => number,
): number[][] {
  return parseCoords(tokens, num);
}
