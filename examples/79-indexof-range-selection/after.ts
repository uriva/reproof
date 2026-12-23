// Eliminating redundant .includes() + .indexOf() double scan.
// After: single indexOf lookup for anchorId, falling back only when < 0.
export function extendSelection(
  items: string[],
  anchorId: string | null,
  fallbackAnchorId: string,
  targetId: string,
): string[] {
  const existingAnchorIndex = anchorId !== null ? items.indexOf(anchorId) : -1;
  const anchorIndex = existingAnchorIndex >= 0 ? existingAnchorIndex : items.indexOf(fallbackAnchorId);
  const targetIndex = items.indexOf(targetId);
  if (anchorIndex < 0 || targetIndex < 0) return [];
  return items.slice(Math.min(anchorIndex, targetIndex), Math.max(anchorIndex, targetIndex) + 1);
}
