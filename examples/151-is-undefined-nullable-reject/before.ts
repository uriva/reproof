// `typeof x === "undefined"` on `string | null` is unsound in Option (null -> false, undefined -> true).
const isUndefined = (v: unknown): v is undefined => typeof v === "undefined";

export function checkMissing(x: string | null): boolean {
  return isUndefined(x);
}
