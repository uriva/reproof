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
  return (
    typeof input === "string" ||
    Boolean(input.options.allowDraft) ||
    input.groups.some((group) => group.some((item) => Boolean(item.meta?.tags?.length)))
  );
}
