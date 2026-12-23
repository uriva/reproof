// Eliminating redundant .includes() + .indexOf() double scan.
// Before: scans items twice for anchorId (.includes then .indexOf).
export function extendSelection(
  items: string[],
  anchorId: string | null,
  fallbackAnchorId: string,
  targetId: string,
): string[] {
  const anchor =
    anchorId !== null && items.includes(anchorId)
      ? anchorId
      : fallbackAnchorId;
  const anchorIndex = items.indexOf(anchor);
  const targetIndex = items.indexOf(targetId);
  if (anchorIndex < 0 || targetIndex < 0) return [];
  return items.slice(Math.min(anchorIndex, targetIndex), Math.max(anchorIndex, targetIndex) + 1);
}
