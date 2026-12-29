// Swapping `"1"` vs `1` in `Record<string, unknown>` must never be proved equivalent
// because `tsBox_String_to_unknown` and `tsBox_Int_to_unknown` are distinct uninterpreted functions.
export function makeEntry(tag: string, rank: number): Record<string, unknown> {
  return {
    tag,
    rank,
    code: "1",
  };
}
