// Algebraic TsAsync: async/await pipeline vs explicit .then chain.
export async function pipeline(
  x: number,
  f: (n: number) => Promise<number>,
  g: (n: number) => Promise<number>,
): Promise<number> {
  const a = await f(x);
  const b = await g(a);
  return b + 1;
}
