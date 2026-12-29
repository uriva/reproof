import type { PriorityLevel } from "./types";

export function formatLevel(
  level: Exclude<PriorityLevel, "urgent">,
  label: string,
) {
  if (!label) return null;
  return (
    {
      low: "[L] ",
      medium: "[M] ",
      high: "[H] ",
    }[level] + label
  );
}
