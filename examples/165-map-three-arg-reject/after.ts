export function tagWithLength(items: string[]): string[] {
  return items.map((item, idx) => `${idx}/${items.length}:${item}`);
}
