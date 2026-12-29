function collectItems(raw: string): string[] {
  return raw.split(",").map((s) => s.trim()).filter((s) => s.length > 0);
}

export function buildOptionalSet(raw: string) {
  const items = collectItems(raw);
  if (items.length === 0) return undefined;
  return new Set(items);
}
