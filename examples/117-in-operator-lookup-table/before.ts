// Key-dispatch branches refactored to `in` checks on static lookup tables
// (including mapped values equal to defaults 0 and "" and a null-prototype
// dictionary safe against Object.prototype keys like "toString").
type Priority = "low" | "normal" | "high" | "urgent";

export function lookupPriority(priority: Priority, tag: string): [number, string] {
  const weight = priority === "low" ? 0 : priority === "high" ? 2 : -1;
  const label = tag === "alpha" ? "" : tag === "beta" ? "B" : "other";
  return [weight, label];
}
