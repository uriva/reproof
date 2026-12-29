import { normalizeTag } from "mock-ver-lib";

export function normalizePair(a: string, b: string): string {
  const y = normalizeTag(b) ?? "";
  const x = normalizeTag(a) ?? "";
  return x + y;
}
