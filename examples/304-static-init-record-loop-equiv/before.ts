const TIER_NAMES = ["alpha", "beta", "gamma"] as const;
const TIER_RANK: Record<string, number> = Object.create(null);

for (let i = 0; i < TIER_NAMES.length; i++) {
  TIER_RANK[TIER_NAMES[i]] = i + 1;
}

export function getTierRank(name: string): number {
  if (name in TIER_RANK) {
    return TIER_RANK[name];
  }
  return 0;
}
