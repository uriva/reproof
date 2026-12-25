// Pure string query and indexing primitives: .includes(), .indexOf(s[, from]),
// and s[i] (Option String with exact out-of-bounds semantics).
export function classifyInput(text: string, marker: string): string {
  if (text.indexOf(marker) === -1) {
    return "missing";
  }
  const first = text.indexOf(marker);
  const second = text.indexOf(marker, first + 1);
  const lead = text[0];
  if (lead === undefined || lead === "") {
    return "empty";
  }
  if (lead === "/" && second >= 0) {
    return "rooted-multi";
  }
  if (second !== -1) {
    return "multi";
  }
  return lead === "/" ? "rooted-single" : "single";
}
