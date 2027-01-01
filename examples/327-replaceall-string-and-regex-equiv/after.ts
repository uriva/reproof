export function normalizeGlob(raw: string): string {
  return raw.split("*").join("(.+)").replace(/\s+/gu, " ").trim();
}
