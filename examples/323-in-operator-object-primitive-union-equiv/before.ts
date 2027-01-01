export type FilterRule =
  | {
      label: string;
      scope?: "local" | "global";
    }
  | string;

export function isGlobalRule(rule: FilterRule | null): boolean {
  if (typeof rule !== "object" || rule === null) {
    return false;
  }
  if (!("label" in rule)) {
    return false;
  }
  if (!("scope" in rule)) {
    return false;
  }
  return rule.scope === "global";
}
