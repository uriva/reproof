import type { PatternSpec } from "./patternTypes";
import { matchesPattern } from "./matcher";

export function allMatchPattern(names: string[], pattern: PatternSpec | undefined): boolean {
  if (!pattern) return true;
  return names.every((name) => matchesPattern(name, pattern));
}

export function hasMatchingTag(tag: string | undefined, activeTags: ReadonlySet<string>): boolean {
  if (!tag) return true;
  return activeTags.has(tag);
}

export function matchesRule(
  plan: { rule?: { pattern?: PatternSpec; tag?: string } },
  names: string[],
  activeTags: ReadonlySet<string>,
): boolean {
  if (!plan.rule) return true;
  return allMatchPattern(names, plan.rule.pattern) && hasMatchingTag(plan.rule.tag, activeTags);
}
