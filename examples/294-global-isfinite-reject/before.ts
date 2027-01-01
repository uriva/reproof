export function checkFinite(x: number | undefined): boolean {
  return isFinite(x as number);
}
