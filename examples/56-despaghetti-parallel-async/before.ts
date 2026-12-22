// Rule 001: sequential independent awaits vs Promise.all (from PATCH / scene route).
export async function loadBoth(
  x: number,
  y: number,
  fetchA: (n: number) => Promise<number>,
  fetchB: (n: number) => Promise<number>,
): Promise<number> {
  const a = await fetchA(x);
  const b = await fetchB(y);
  return a + b;
}
