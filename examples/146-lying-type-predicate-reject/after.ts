export function unsafeLength(x: string | null): number {
  return x === null ? 0 : x.length;
}
