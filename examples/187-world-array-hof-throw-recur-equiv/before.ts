import type { PatternSpec } from "./patternTypes";
import { formatEntry } from "./formatEntry";
import { allMatchPattern, hasMatchingTag } from "./sharedMatch";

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
  return plans.find((plan) => isPlanActive(plan, items, activeTags));
}

function isPlanActive(
  plan: PlanOption,
  items: string[],
  activeTags: ReadonlySet<string>,
): boolean {
  if (!plan.rule) return true;
  const names = items
    .filter((item) => item !== "")
    .map((item) => formatEntry(item, !!plan.upper));
  return allMatchPattern(names, plan.rule.pattern) && hasMatchingTag(plan.rule.tag, activeTags);
}
