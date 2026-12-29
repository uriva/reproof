import { normalizeTag } from "mock-ver-lib";

export function safeNormalize(raw: string): string {
  try {
    return normalizeTag(raw) ?? "fallback";
  } catch {
    return "error";
  }
}
