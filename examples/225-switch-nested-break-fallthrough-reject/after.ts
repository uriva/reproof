export function classifyTag(code: number, flag: boolean): number {
  if (code === 1 && flag) {
    return 10;
  }
  if (code === 2) {
    return 2;
  }
  return 0;
}
