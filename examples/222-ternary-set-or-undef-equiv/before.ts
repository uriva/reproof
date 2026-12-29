function collectItems(raw: string): string[] {
  return raw.split(",").map((s) => s.trim()).filter((s) => s.length > 0);
}

export function buildOptionalSet(raw: string) {
  const items = collectItems(raw);
  return items.length > 0 ? new Set(items) : undefined;
}
