// Object.entries() on an open index-signature / Record<string, number> type MUST be rejected loudly.
export function copyOpenEntries(bag: Record<string, number>): Record<string, any> {
  const out: Record<string, any> = Object.create(null);
  for (const [k, v] of Object.entries(bag)) {
    out[k] = v;
  }
  return out;
}
