import { formatSharedPrompt, type TaskPrompt } from "./sharedFormat";

export function formatTaskNotice(prompt: TaskPrompt): string {
  return ["Action required.", formatSharedPrompt(prompt)].join("\n\n");
}
