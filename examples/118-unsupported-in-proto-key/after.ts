const TABLE: Record<string, string> = { a: "alpha" };

export function lookupLabel(key: string): string {
  return key in TABLE ? TABLE[key] : "other";
}
