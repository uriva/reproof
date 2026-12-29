import { compareTag, normalizeTag } from "mock-ver-lib";

type RangeMode = "major" | "minor" | "patch";

const MODE_PREFIXES = {
  major: ">=",
  minor: "^",
  patch: "~",
} as const;

export function formatRangeTag(raw: string, other: string, mode: RangeMode): string | null {
  const norm = normalizeTag(raw);
  if (!norm) return null;
  if (compareTag(norm, other) > 0) {
    return MODE_PREFIXES[mode] + normalizeTag(other);
  }
  return norm;
}
