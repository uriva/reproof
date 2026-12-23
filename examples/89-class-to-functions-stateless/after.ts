// Level 1 class elimination: plain module-scope functions (no class, no `this`).
type Dir = "Left" | "Right" | "Up" | "Down";

const keyOffset = (dir: Dir, rowLength: number): number =>
  dir === "Left"
    ? -1
    : dir === "Right"
    ? 1
    : dir === "Up"
    ? -rowLength
    : dir === "Down"
    ? rowLength
    : 0;

export const targetIndex = (
  dir: Dir,
  index: number,
  columns: number,
  count: number,
): number | null => {
  const rowLength = Math.max(1, columns);
  const target = index + keyOffset(dir, rowLength);
  if (target >= 0 && target < count) return target;
  return dir === "Down" && Math.floor(index / rowLength) !== Math.floor((count - 1) / rowLength)
    ? count - 1
    : null;
};
