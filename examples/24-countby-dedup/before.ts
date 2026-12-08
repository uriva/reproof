// Hermetic kernel for the countBy dedup in silly-nlp.
// countEntries models the result of the counting loop shared by majority,
// appearMoreThan and topByCount (entries of the counts record built by
// applying the equivalence function to each element). The extraction
// assumptions, stated here: the shared helper body is textually the loop
// that appeared in all three functions, calling equivalence(element) once
// per element exactly as before; and the `original` record each loop built
// was dead (never read - majority returns the max entry's key), so dropping
// it is unobservable. pickMax/keysAbove/topKeys model the downstream
// max/filter/sort/take expressions, identical in both versions and here
// universally quantified like countEntries.
export function trio(
  countEntries: (elements: string[]) => [string, number][],
  elements: string[],
  n: number,
  pickMax: (entries: [string, number][]) => string,
  keysAbove: (entries: [string, number][], n: number) => string[],
  topKeys: (entries: [string, number][], n: number) => string[],
): [string, string[], string[]] {
  const entries = countEntries(elements);
  return [pickMax(entries), keysAbove(entries, n), topKeys(entries, n)];
}
