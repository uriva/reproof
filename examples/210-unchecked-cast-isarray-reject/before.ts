export function checkCastArray(x: unknown): boolean {
  const arr = x as number[];
  return Array.isArray(arr);
}
