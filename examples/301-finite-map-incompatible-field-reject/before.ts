const BAD_CATALOG = {
  "a": { code: "a", tag: "primary" },
  "b": { code: "b", tag: 42 },
} as const;

export function readCode(k: "a" | "b"): string {
  return BAD_CATALOG[k].code;
}
