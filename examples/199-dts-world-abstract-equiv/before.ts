import { compareTag, normalizeTag } from "mock-ver-lib";

type RangeMode = "major" | "minor" | "patch";

export function formatRangeTag(raw: string, other: string, mode: RangeMode): string | null {
  const norm = normalizeTag(raw);
  if (!norm) return null;
  const cmp = compareTag(norm, other);
  if (cmp > 0) {
    return {
      major: ">=",
      minor: "^",
      patch: "~",
    }[mode] + normalizeTag(other);
  }
  return norm;
}
