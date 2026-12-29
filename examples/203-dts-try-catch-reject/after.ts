import { normalizeTag } from "mock-ver-lib";

export function safeNormalize(raw: string): string {
  try {
    const out = normalizeTag(raw);
    return out !== null ? out : "fallback";
  } catch {
    return "error";
  }
}
