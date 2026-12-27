// Switch statement refactored to a record lookup table with Array.prototype.find + optional chaining.
interface StatusEntry {
  code: string;
  label: string;
}

const STATUS_LABELS: StatusEntry[] = [
  { code: "ok", label: "Succeeded" },
  { code: "created", label: "Resource created" },
  { code: "accepted", label: "Queued for processing" },
  { code: "redirect", label: "Moved permanently" },
  { code: "bad_request", label: "Invalid input" },
  { code: "denied", label: "Access denied" },
  { code: "missing", label: "Not found" },
  { code: "timeout", label: "Request timed out" },
];

export function statusLabel(code: string): string {
  return STATUS_LABELS.find((entry) => entry.code === code)?.label ?? "Unknown status";
}
