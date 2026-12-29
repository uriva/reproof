type A = { kind: "a"; n: number };
type B = { kind: "b"; s: string };
type C = { kind: "c"; flag: boolean };
type U = A | B | C;

function routePrim(k: number): number {
  let out = 0;
  switch (k) {
    case 1:
    case 2:
    default:
      out = 10;
      break;
    case 3:
      out = 30;
      break;
  }
  return out;
}

export function routeCode(u: U, k: number): number {
  let base = 0;
  switch (u.kind) {
    case "a":
      base = u.n;
      break;
    case "b":
    case "c":
    default:
      base = -1;
      break;
  }
  return base + routePrim(k);
}
