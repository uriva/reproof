export interface ChoiceItem {
  label: string;
  detail?: string;
}

export interface ChoiceGroup {
  heading?: string;
  items?: ChoiceItem[];
}

function formatLine(item: ChoiceItem, idx: number): string {
  return item.detail?.trim()
    ? `${idx + 1}. ${item.label} - ${item.detail.trim()}`
    : `${idx + 1}. ${item.label}`;
}

export function renderChoices(group?: ChoiceGroup): string {
  const heading = group?.heading?.trim() || "Untitled";
  const lines = group?.items?.map((item, idx) => formatLine(item, idx)) ?? [];
  return [heading, ...lines].join("\n");
}
