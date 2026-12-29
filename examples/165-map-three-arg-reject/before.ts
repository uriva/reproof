export function tagWithLength(items: string[]): string[] {
  return items.map((item, idx, arr) => `${idx}/${arr.length}:${item}`);
}
