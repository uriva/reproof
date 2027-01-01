const TIERS = ["bronze", "silver", "gold"] as const;
type Tier = (typeof TIERS)[number];

const TIER_BONUS: Record<Tier, number> = {
  bronze: 1,
  silver: 2,
  gold: 5,
};

export interface OrderItem {
  tier: Tier;
  qty: number;
}

export function totalPoints(items: OrderItem[]): number {
  return items.reduce((acc, item) => acc + TIER_BONUS[item.tier] * item.qty, 0);
}
