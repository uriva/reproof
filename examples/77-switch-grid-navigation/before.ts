// Switch statement + Math.floor(a / b) + string literal union.
// Before: separate offset() switch helper + unconditional Math.floor isLastRow check.
type ArrowKey = "ArrowLeft" | "ArrowRight" | "ArrowUp" | "ArrowDown";

function offset(key: ArrowKey, rowLength: number): number {
  switch (key) {
    case "ArrowLeft": return -1;
    case "ArrowRight": return 1;
    case "ArrowUp": return -rowLength;
    case "ArrowDown": return rowLength;
    default: return 0;
  }
}

export function targetIndex(
  key: ArrowKey,
  index: number,
  columns: number,
  count: number,
): number | null {
  const rowLength = Math.max(1, columns);
  const target = index + offset(key, rowLength);
  if (target >= 0 && target < count) return target;
  const isLastRow = Math.floor(index / rowLength) === Math.floor((count - 1) / rowLength);
  return key === "ArrowDown" && !isLastRow ? count - 1 : null;
}
