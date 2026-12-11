// Hermetic kernel for the prompt2bot geo.ts LOC rewrite
// (uriva/prompt2bot, server/src/geo.ts `gmapToPointsOfInterest`).
// The old folders branch is a nested loop: for each Folder element it
// reads the folder name once, then pushes {folder, placemark} for each
// Placemark in document order. This kernel fixes one folder with two
// placemarks (abstracted as numbers; `pairUp` universally quantifies
// the real (placemark) => ({folder: name, placemark}) construction,
// modelled as the tuple [name, placemarkId]). The `before` body is
// that loop's enumeration order.
export function pairTwo(
  name: string,
  p0: number,
  p1: number,
  pairUp: (name: string, p: number) => [string, number],
): [string, number][] {
  return [pairUp(name, p0), pairUp(name, p1)];
}
