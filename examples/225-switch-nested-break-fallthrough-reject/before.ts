export function classifyTag(code: number, flag: boolean): number {
  let out = 0;
  switch (code) {
    case 1:
      if (flag) {
        out = 10;
        break;
      }
    case 2:
      out += 2;
      break;
  }
  return out;
}
