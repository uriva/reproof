let TIERS = ["bronze", "silver", "gold"] as const;
type Tier = (typeof TIERS)[number];

let TIER_BONUS: Record<Tier, number> = {
  bronze: 1,
  silver: 2,
  gold: 5,
};

export interface OrderItem {
  tier: Tier;
  qty: number;
}

export function totalPoints(items: OrderItem[]): number {
  let total = 0;
  for (let { tier, qty } of items) {
    let bonus = TIER_BONUS[tier];
    total += bonus * qty;
  }
  return total;
}
