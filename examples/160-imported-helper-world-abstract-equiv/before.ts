import { buildApprovalLine } from "./digest";
import type { TaskPrompt } from "./sharedFormat";

export function formatTaskNotice(prompt: TaskPrompt): string {
  const body = [
    prompt.kind === "confirm" ? "Confirmation" : "Choice",
    prompt.title,
    prompt.note?.trim() || "",
    prompt.kind === "confirm" ? buildApprovalLine(prompt.title) : "Pick an option.",
  ]
    .filter(Boolean)
    .join("\n");
  return ["Action required.", body].join("\n\n");
}
