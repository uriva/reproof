import type { PriorityLevel } from "./types";

const LEVEL_TAGS = {
  low: "[L] ",
  medium: "[M] ",
  high: "[H] ",
} as const;

export function formatLevel(
  level: Extract<PriorityLevel, "low" | "medium" | "high">,
  label: string,
) {
  if (!label) return null;
  return LEVEL_TAGS[level] + label;
}
