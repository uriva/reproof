export function filterInSwitch(k: number, xs: number[]): number {
  let out = 0;
  switch (k) {
    case 1: {
      const kept = xs.filter((el, i) => {
        if (i === 0) break;
        return el > 0;
      });
      out = kept.length;
      break;
    }
    default:
      out = 0;
      break;
  }
  return out;
}
