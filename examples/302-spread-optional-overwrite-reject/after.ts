const REGION_CATALOG = {
  "a": { code: "a", tag: "primary" },
  "b": { code: "b" },
} as const;

export function mergeRegion(k: "a" | "b"): string {
  const merged = { tag: "fallback", ...REGION_CATALOG[k] };
  return merged.tag !== undefined ? merged.tag : "none";
}
