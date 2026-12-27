// Tuple lookup tables with Option truthiness narrowing (`if (hit)` and `hit ? hit[1] : ...`)
// and optional tuple indexing (`?.[1]`).
function tierName(score: number): string {
  if (score >= 90) return "platinum";
  if (score >= 75) return "gold";
  if (score >= 60) return "silver";
  if (score >= 40) return "bronze";
  if (score >= 20) return "basic";
  return "starter";
}

function channelPrefix(channel: string): string {
  switch (channel) {
    case "web":
      return "W:";
    case "mobile":
      return "M:";
    case "api":
      return "A:";
    default:
      return "O:";
  }
}

function tagSuffix(tag: string): string {
  switch (tag) {
    case "vip":
      return " [VIP]";
    case "beta":
      return " [BETA]";
    case "staff":
      return " [STAFF]";
    default:
      return "";
  }
}

export function resolveTierLabel(score: number, channel: string, tag: string): string {
  return channelPrefix(channel) + tierName(score) + tagSuffix(tag);
}
