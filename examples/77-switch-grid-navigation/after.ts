// Switch statement + Math.floor(a / b) + string literal union.
// After: inline offset into switch and only compute isLastRow on ArrowDown.
type ArrowKey = "ArrowLeft" | "ArrowRight" | "ArrowUp" | "ArrowDown";

export function targetIndex(
  key: ArrowKey,
  index: number,
  columns: number,
  count: number,
): number | null {
  const rowLength = Math.max(1, columns);
  switch (key) {
    case "ArrowLeft": {
      const target = index - 1;
      return target >= 0 && target < count ? target : null;
    }
    case "ArrowRight": {
      const target = index + 1;
      return target >= 0 && target < count ? target : null;
    }
    case "ArrowUp": {
      const target = index - rowLength;
      return target >= 0 && target < count ? target : null;
    }
    case "ArrowDown": {
      const target = index + rowLength;
      if (target >= 0 && target < count) return target;
      const isLastRow = Math.floor(index / rowLength) === Math.floor((count - 1) / rowLength);
      return isLastRow ? null : count - 1;
    }
    default:
      return index >= 0 && index < count ? index : null;
  }
}
