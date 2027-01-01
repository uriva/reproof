export function normalizeGlob(raw: string): string {
  return raw.replaceAll("*", "(.+)").replaceAll(/\s+/gu, " ").trim();
}
