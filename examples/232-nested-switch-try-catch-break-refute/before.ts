export function nestedSwitchBreak(a: number, b: number): number {
  let out = 0;
  switch (a) {
    case 1:
      if (b === 99) break;
      switch (b) {
        case 2:
          try {
            throw new Error("e");
          } catch {
            break;
          }
          break;
        default:
          break;
      }
      out = 50;
      break;
    default:
      break;
  }
  return out;
}
