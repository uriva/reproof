const KIB = 1 << 10;
const FLAG_READ = 1 << 0;
const FLAG_WRITE = 1 << 1;
const COMBINED_FLAGS = (FLAG_READ | FLAG_WRITE) ^ FLAG_READ;
const MASKED = (15 & ~FLAG_READ) >>> 1;
const SHIFTED = (MASKED << 2) >> 1;

const BASE_CONFIG = Object.freeze({
  limits: Object.freeze({
    baseBytes: 4 * KIB,
    extra: SHIFTED + COMBINED_FLAGS,
  }),
});

const BASE_BUDGETS: Record<string, number> = Object.freeze({
  free: BASE_CONFIG.limits.baseBytes,
  standard: BASE_CONFIG.limits.baseBytes + 2 * KIB,
});

const ALL_BUDGETS: Record<string, number> = Object.freeze({
  ...BASE_BUDGETS,
  standard: BASE_CONFIG.limits.baseBytes + 4 * KIB,
  pro: BASE_CONFIG.limits.baseBytes * 2 + BASE_CONFIG.limits.extra,
});

const BASE_STEPS = Object.freeze([1, 2]);
const ALL_STEPS = Object.freeze([...BASE_STEPS, 4]);

export function resolveTierBudget(tier: "free" | "standard" | "pro", stepIndex: number): number {
  const base = ALL_BUDGETS[tier];
  const mult = ALL_STEPS[stepIndex] ?? 1;
  return base * mult;
}
