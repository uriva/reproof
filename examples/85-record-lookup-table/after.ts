// Key-dispatch ternary chain -> Partial<Record<K, V>> lookup object literal.
// After: lookup table indexed by kind with nullish coalescing.
type JobKind = "pending" | "processing" | "saving" | "completed" | "failed";

const BUSY_MSG = "Wait for this job to finish before editing.";

const NOTICE_BY_KIND: Partial<Record<JobKind, string>> = {
  failed: "Retry the failed save before editing.",
  saving: BUSY_MSG,
  processing: BUSY_MSG,
};

export function statusNotice(busy: boolean, kind: JobKind): string | null {
  return busy
    ? "Wait for the current batch to finish."
    : NOTICE_BY_KIND[kind] ?? null;
}
