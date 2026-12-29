export function routeCode(k: number): number {
  let out = 0;
  switch (k) {
    default:
      out = 1;
    case 2:
      out = out + 2;
      break;
  }
  return out;
}
