import { normalizeTag } from "mock-ver-lib";

export function normalizePair(a: string, b: string): string {
  const x = normalizeTag(a) ?? "";
  const y = normalizeTag(b) ?? "";
  return x + y;
}
