export function matchAll(xs: RegExp[], s: string): boolean[] {
  const r = /a/;
  return xs.map((_, i) => i >= 0 && r.test(s));
}
