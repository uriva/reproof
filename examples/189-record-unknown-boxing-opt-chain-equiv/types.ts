export interface OptionEntry {
  label: string;
  note?: string;
}

export interface NoticeInput {
  kind: "alert" | "prompt";
  title: string;
  detail?: {
    category?: string;
    summary?: string;
  };
  prompt?: {
    heading?: string;
    choices?: OptionEntry[];
    batch?: string[];
  };
}

export interface NoticeCard {
  header?: Record<string, unknown>;
  sections?: Array<Record<string, unknown>>;
}

export function formatPromptLine(entry: OptionEntry, idx: number): string {
  return entry.note?.trim()
    ? `${idx + 1}. ${entry.label} - ${entry.note.trim()}`
    : `${idx + 1}. ${entry.label}`;
}
