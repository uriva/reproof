export interface ChoiceItem {
  label: string;
  detail?: string;
}

export interface ChoiceGroup {
  heading?: string;
  items?: ChoiceItem[];
}

export function renderChoices(group?: ChoiceGroup): string {
  return [
    group?.heading?.trim() || "Untitled",
    ...(group?.items?.map((item, idx) =>
      item.detail?.trim()
        ? `${idx + 1}. ${item.label} - ${item.detail.trim()}`
        : `${idx + 1}. ${item.label}`,
    ) ?? []),
  ].join("\n");
}
