interface RuleItem {
  meta?: {
    tags?: string[];
  };
}

interface RuleConfig {
  options: {
    allowDraft?: boolean;
  };
  groups: RuleItem[][];
}

export function hasActiveFlag(input: RuleConfig | string): boolean {
  if (typeof input === "string") return true;
  if (input.options.allowDraft) return true;
  return input.groups.some((group) => group.some((item) => Boolean(item.meta?.tags?.length)));
}
