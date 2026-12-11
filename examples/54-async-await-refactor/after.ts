export function pipeline(
  x: number,
  f: (n: number) => Promise<number>,
  g: (n: number) => Promise<number>,
): Promise<number> {
  return f(x).then((a) => g(a).then((b) => b + 1));
}
