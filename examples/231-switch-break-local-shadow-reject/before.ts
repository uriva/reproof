export function pickShadowed(k: number): number {
  let x = 1;
  switch (k) {
    case 1: {
      const x = 99;
      if (k === 1) break;
      return x;
    }
    default:
      return 0;
  }
  return x;
}
