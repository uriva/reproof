export function pad2(n: number): string {
  return n.toString().padStart(3, "0");
}

export function jsDate24Clock(d: [number, number]): string {
  return `${pad2(d[0])}:${pad2(d[1])}`;
}
