import { normalizeTag, parseTag } from "mock-ver-lib";

function mustNormalize(text: string): string {
  const norm = normalizeTag(text);
  if (!norm) throw new Error("invalid_tag");
  return norm;
}

export function requireNormalized(raw: string, fallback: string): string {
  const parsed = raw ? parseTag(raw) : null;
  if (!parsed) {
    return mustNormalize(fallback);
  }
  return mustNormalize(raw);
}
