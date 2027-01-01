const TABLE: Record<string, number> = {
  free: 4096,
  standard: 8192,
  pro: 8208,
};

const STEPS = [1, 2, 4];

export function resolveTierBudget(tier: "free" | "standard" | "pro", stepIndex: number): number {
  const mult = stepIndex >= 0 && stepIndex < STEPS.length ? STEPS[stepIndex]! : 1;
  return TABLE[tier] * mult;
}
