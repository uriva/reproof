import { normalizeTag, parseTag } from "mock-ver-lib";

export function readMajor(raw: string): number {
  const p = parseTag(raw);
  if (p === null) return 0;
  normalizeTag(raw);
  return p.major;
}
