import type { PatternSpec } from "./patternTypes";
import { formatEntry } from "./formatEntry";
import { matchesRule } from "./sharedMatch";

export interface PlanOption {
  rule?: {
    pattern?: PatternSpec;
    tag?: string;
  };
  upper?: boolean;
}

export function selectMatchingPlan(
  plans: PlanOption[],
  items: string[],
  activeTags: ReadonlySet<string>,
): PlanOption | undefined {
  return plans.find((plan) => {
    if (!plan.rule) return true;
    const names = items
      .filter((item) => item !== "")
      .map((item) => formatEntry(item, !!plan.upper));
    return matchesRule(plan, names, activeTags);
  });
}
