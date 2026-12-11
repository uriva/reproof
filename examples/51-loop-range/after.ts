export function range(start: number, end: number): number[] {
  const count = end > start ? end - start : 0;
  const result: number[] = new Array(count);
  for (let i = 0; i < count; i++) {
    result[i] = start + i;
  }
  return result;
}
