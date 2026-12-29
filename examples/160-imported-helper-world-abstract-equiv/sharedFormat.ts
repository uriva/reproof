import { buildApprovalLine } from "./digest";

export interface TaskPrompt {
  kind: "confirm" | "choice";
  title: string;
  note?: string;
}

export function formatSharedPrompt(prompt: TaskPrompt): string {
  return [
    prompt.kind === "confirm" ? "Confirmation" : "Choice",
    prompt.title,
    prompt.note?.trim() || "",
    prompt.kind === "confirm" ? buildApprovalLine(prompt.title) : "Pick an option.",
  ]
    .filter(Boolean)
    .join("\n");
}
