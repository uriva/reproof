// Value-returning `string && boolean` evaluates to `""` (not `false`) when `topic === ""`.
// Reproof must reject this loudly instead of silently coercing to `Bool`.
export function hasGroupPrefix(topic: string) {
  const res = topic && topic.startsWith("group/");
  return res;
}
