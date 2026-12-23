// Level 1 class elimination: stateless class with private helper method -> module-scope function.
type Dir = "Left" | "Right" | "Up" | "Down";

export class GridNavigator {
  targetIndex(dir: Dir, index: number, columns: number, count: number): number | null {
    const rowLength = Math.max(1, columns);
    const target = index + this.offset(dir, rowLength);
    if (target >= 0 && target < count) return target;
    const isLastRow = Math.floor(index / rowLength) === Math.floor((count - 1) / rowLength);
    return dir === "Down" && !isLastRow ? count - 1 : null;
  }

  private offset(dir: Dir, rowLength: number): number {
    switch (dir) {
      case "Left": return -1;
      case "Right": return 1;
      case "Up": return -rowLength;
      case "Down": return rowLength;
      default: return 0;
    }
  }
}
