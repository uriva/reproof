export const pickMode = (
  tag: string | null,
  limit: number | null,
  enabled: boolean | null,
): string => {
  if (tag === "fast") {
    return "fast";
  }
  if (0 === limit) {
    return "zero";
  }
  if (enabled === true) {
    return "on";
  }
  return tag !== "slow" ? "default" : "slow";
};
