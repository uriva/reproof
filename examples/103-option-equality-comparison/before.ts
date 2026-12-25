// Sound Option equality: comparing Option T directly with T is equivalent to
// guarding against null/undefined first.
export function pickMode(
  tag: string | null,
  limit: number | null,
  enabled: boolean | null,
): string {
  if (tag !== null && tag === "fast") {
    return "fast";
  }
  if (limit !== null && 0 === limit) {
    return "zero";
  }
  if (enabled !== null && enabled === true) {
    return "on";
  }
  if (tag === null || tag !== "slow") {
    return "default";
  }
  return "slow";
}
