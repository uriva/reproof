export type FilterRule =
  | {
      label: string;
      scope?: "local" | "global";
    }
  | string;

export function isGlobalRule(rule: FilterRule | null): boolean {
  return (
    typeof rule === "object" &&
    rule !== null &&
    "label" in rule &&
    "scope" in rule &&
    rule.scope === "global"
  );
}
