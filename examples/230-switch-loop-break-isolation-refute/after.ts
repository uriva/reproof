export function sumWithSwitchLoop(mode: number, xs: number[]): number {
  let total = 0;
  switch (mode) {
    case 1:
      if (xs.length === 0) {
        total = 99;
        break;
      }
      for (const x of xs) {
        if (x < 0) {
          return total;
        }
        total += x;
      }
      total += 10;
      break;
    default:
      total = 1;
      break;
  }
  return total;
}
