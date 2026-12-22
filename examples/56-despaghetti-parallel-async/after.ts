export async function loadBoth(
  x: number,
  y: number,
  fetchA: (n: number) => Promise<number>,
  fetchB: (n: number) => Promise<number>,
): Promise<number> {
  const [a, b] = await Promise.all([fetchA(x), fetchB(y)]);
  return a + b;
}
