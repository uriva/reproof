export function hasDigit(s: string): boolean {
  const re = /\d/g;
  return re.test(s);
}
