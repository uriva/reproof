// Key-dispatch ternary chain -> Partial<Record<K, V>> lookup object literal.
// Before: repeated key comparisons returning messages.
type JobKind = "pending" | "processing" | "saving" | "completed" | "failed";

export function statusNotice(busy: boolean, kind: JobKind): string | null {
  if (busy) return "Wait for the current batch to finish.";
  if (kind === "failed") return "Retry the failed save before editing.";
  if (kind === "saving" || kind === "processing") {
    return "Wait for this job to finish before editing.";
  }
  return null;
}
