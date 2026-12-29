export function routeCode(k: number): number {
  let out = 0;
  switch (k) {
    case 1:
      out = 1;
    default:
      out = out + 2;
      break;
  }
  return out;
}
