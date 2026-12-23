// Level 2 class elimination: mutable stateful class -> explicit state record + pure functions.
class RangeSelector {
  private items: string[] = [];
  private anchor: string | null = null;

  has(id: string): boolean {
    return this.items.includes(id);
  }

  selectOnly(id: string | null): void {
    this.items = id !== null ? [id] : [];
    this.anchor = id;
  }

  extendTo(orderedIds: string[], fallbackAnchor: string, targetId: string): void {
    const anchor =
      this.anchor !== null && orderedIds.includes(this.anchor)
        ? this.anchor
        : fallbackAnchor;
    const anchorIndex = orderedIds.indexOf(anchor);
    const targetIndex = orderedIds.indexOf(targetId);
    if (anchorIndex < 0 || targetIndex < 0) return;
    this.items = orderedIds.slice(Math.min(anchorIndex, targetIndex), Math.max(anchorIndex, targetIndex) + 1);
    this.anchor = anchor;
  }
}

export function runSelection(
  orderedIds: string[],
  initialAnchor: string | null,
  fallbackAnchor: string,
  targetId: string,
  queryId: string,
): boolean {
  const sel = new RangeSelector();
  sel.selectOnly(initialAnchor);
  sel.extendTo(orderedIds, fallbackAnchor, targetId);
  return sel.has(queryId);
}
