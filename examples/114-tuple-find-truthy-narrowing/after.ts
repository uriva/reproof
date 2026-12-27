// Tuple lookup tables with Option truthiness narrowing (`if (hit)` and `hit ? hit[1] : ...`)
// and optional tuple indexing (`?.[1]`).
const TIER_TABLE: [number, string][] = [
  [90, "platinum"],
  [75, "gold"],
  [60, "silver"],
  [40, "bronze"],
  [20, "basic"],
];

const CHANNEL_TABLE: [string, string][] = [
  ["web", "W:"],
  ["mobile", "M:"],
  ["api", "A:"],
];

const TAG_TABLE: [string, string][] = [
  ["vip", " [VIP]"],
  ["beta", " [BETA]"],
  ["staff", " [STAFF]"],
];

function tierName(score: number): string {
  const hit = TIER_TABLE.find((entry) => score >= entry[0]);
  if (hit) {
    return hit[1];
  }
  return "starter";
}

function channelPrefix(channel: string): string {
  const hit = CHANNEL_TABLE.find((entry) => entry[0] === channel);
  return hit ? hit[1] : "O:";
}

function tagSuffix(tag: string): string {
  return TAG_TABLE.find((entry) => entry[0] === tag)?.[1] ?? "";
}

export function resolveTierLabel(score: number, channel: string, tag: string): string {
  return channelPrefix(channel) + tierName(score) + tagSuffix(tag);
}
