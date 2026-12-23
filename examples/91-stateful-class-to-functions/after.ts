// Level 2 class elimination: plain state record + module-scope pure state-transition functions.
interface SelectorState {
  items: string[];
  anchor: string | null;
}

const selectOnly = (id: string | null): SelectorState => ({
  items: id !== null ? [id] : [],
  anchor: id,
});

const extendTo = (
  state: SelectorState,
  orderedIds: string[],
  fallbackAnchor: string,
  targetId: string,
): SelectorState => {
  const { anchor: curAnchor } = state;
  const existingIdx = curAnchor !== null ? orderedIds.indexOf(curAnchor) : -1;
  const anchorIndex = existingIdx >= 0 ? existingIdx : orderedIds.indexOf(fallbackAnchor);
  const targetIndex = orderedIds.indexOf(targetId);
  if (anchorIndex < 0 || targetIndex < 0) return state;
  const nextAnchor = curAnchor !== null && existingIdx >= 0 ? curAnchor : fallbackAnchor;
  return {
    items: orderedIds.slice(Math.min(anchorIndex, targetIndex), Math.max(anchorIndex, targetIndex) + 1),
    anchor: nextAnchor,
  };
};

const hasItem = ({ items }: SelectorState, id: string): boolean => items.includes(id);

export function runSelection(
  orderedIds: string[],
  initialAnchor: string | null,
  fallbackAnchor: string,
  targetId: string,
  queryId: string,
): boolean {
  const s1 = selectOnly(initialAnchor);
  const s2 = extendTo(s1, orderedIds, fallbackAnchor, targetId);
  return hasItem(s2, queryId);
}
