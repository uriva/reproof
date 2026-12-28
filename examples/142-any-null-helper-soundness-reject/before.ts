// Negative soundness test: `any` already includes `null`/`undefined`, so
// passing `x: any` into a helper expecting `any | null` must NEVER wrap `x`
// in `Option.some` and collapse `v == null` to `false`.
export function isMissing(v: any | null): boolean {
  return v == null;
}

export function check(x: any): boolean {
  return false;
}
