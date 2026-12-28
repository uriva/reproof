// Static lookup tables with `in` membership checks:
// - WEIGHTS maps "low" -> 0 (Int default) and "high" -> 2; `priority in WEIGHTS`
//   distinguishes present key "low" (0) from absent keys (-1).
// - LABELS uses a null-prototype dictionary so `tag in LABELS` is false for
//   Object.prototype keys like "toString" and preserves present empty string "".
type Priority = "low" | "normal" | "high" | "urgent";

const WEIGHTS: Record<string, number> = {
  low: 0,
  high: 2,
};

const LABELS: Record<string, string> = Object.assign(Object.create(null), {
  alpha: "",
  beta: "B",
});

export function lookupPriority(priority: Priority, tag: string): [number, string] {
  const weight = priority in WEIGHTS ? WEIGHTS[priority] : -1;
  const label = tag in LABELS ? LABELS[tag] : "other";
  return [weight, label];
}
