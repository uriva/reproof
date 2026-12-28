// Plain object lookup with an unrestricted string key: `key in TABLE` is true
// for Object.prototype keys like "toString" in JS, so reproof rejects it loudly.
export function lookupLabel(key: string): string {
  if (key === "a") return "alpha";
  return "other";
}
