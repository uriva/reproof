export function stepA(x: string): boolean {
  if (x === "a_err") throw new Error("a");
  return x.startsWith("a");
}

export function stepB(x: string): boolean {
  if (x === "b_err") throw new Error("b");
  return x.endsWith("b");
}
