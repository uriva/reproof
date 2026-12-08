// Pure refactor: De Morgan's law.
export function notBoth(a: boolean, b: boolean): boolean {
  return !a || !b;
}
