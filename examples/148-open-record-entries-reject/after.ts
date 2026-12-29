export function copyOpenEntries(bag: Record<string, number>): Record<string, any> {
  const res: Record<string, any> = Object.create(null);
  for (const [key, val] of Object.entries(bag)) {
    res[key] = val;
  }
  return res;
}
