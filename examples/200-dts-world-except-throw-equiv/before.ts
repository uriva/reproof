import { normalizeTag, parseTag } from "mock-ver-lib";

export function requireNormalized(raw: string, fallback: string): string {
  const parsed = raw ? parseTag(raw) : null;
  if (!parsed) {
    const norm = normalizeTag(fallback);
    if (!norm) throw new Error("invalid_tag");
    return norm;
  }
  const norm = normalizeTag(raw);
  if (!norm) throw new Error("invalid_tag");
  return norm;
}
