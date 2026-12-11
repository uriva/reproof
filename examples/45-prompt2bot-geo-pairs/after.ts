// Hermetic kernel for the prompt2bot geo.ts LOC rewrite
// (uriva/prompt2bot, server/src/geo.ts `gmapToPointsOfInterest`).
// The new folders branch is gamla
//   mapCat((folder) => map(withFolder(getText(folder, "name")))
//     (Array.from(folder.getElementsByTagName("Placemark"))))(folders)
// i.e. per folder, map the pairing over the placemarks; the `after`
// body with `pairUp` as `withFolder` applied to the once-read name.
// Stated correspondence, by inspection of the real diff:
// - Folder name read once per folder before its inner iteration in
//   both versions (old: `const folderName = ...` before the inner
//   loop; new: `withFolder(getText(folder, "name"))` evaluates
//   getText before the inner Array.from/map). Read *count* is not
//   modelled in the kernel (name is a value parameter here).
// - Placemark snapshot: both take `Array.from(...)` over the same
//   `getElementsByTagName("Placemark")` collection at the same point
//   per folder (textually retained), so live-collection behaviour
//   and document order are unchanged.
// - Outer folder loop -> mapCat flattening (chunk order, empty
//   folders contributing no chunk) is outside this per-folder
//   kernel; it rests on gamla mapCat's collect-then-flatten-in-order
//   (reproof example 35) plus full-path differential JS checks in
//   prompt2bot (crafted KMZs with 0/1/many folders and placemarks).
// - The no-Folder Document branch is the same per-folder pairing
//   with the constant name "" (the kernel quantifies over all names),
//   keeping the old `if (doc)` guard: no Document element yields []
//   (new ternary yields [] exactly when the [0] lookup is undefined).
// - unzipKml's entry loop becomes sequentialMap over the retained
//   .kml-filtered entries: sequential await per entry, first
//   rejection abandons later entries and skips terminateWorkers --
//   exactly the old loop -- with `await zipReader.close()` retained
//   between the empty-check and the loop at the same point. This
//   sequential correspondence is outside this pairing kernel and
//   differentially verified in prompt2bot (entry-order, decoy and
//   duplicate doc.kml entries, no-.kml throw).
// - DOM element types, getElementsByTagName exceptions, and object
//   identity are outside the subset; the collection expressions are
//   retained verbatim, and placemark count here is fixed at two per
//   the established kernel pattern (arbitrary counts covered by the
//   prompt2bot differential checks).
export function pairTwo(
  name: string,
  p0: number,
  p1: number,
  pairUp: (name: string, p: number) => [string, number],
): [string, number][] {
  return [p0, p1].map((p: number) => pairUp(name, p));
}
