export function extractNormalizedTag(text: string): string | undefined {
  const m = text.trim().match(/^[a-z]+/i);
  if (!m) return undefined;
  const head = m[0];
  if (head === undefined) return undefined;
  return head.replace(/\s+/g, "");
}
