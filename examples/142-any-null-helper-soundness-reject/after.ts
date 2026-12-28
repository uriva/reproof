export function isMissing(v: any | null): boolean {
  return v == null;
}

export function check(x: any): boolean {
  return isMissing(x);
}
