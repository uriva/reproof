// Refactor: sort a local filtered array in place using an O(1) Record rank lookup.
type Panel =
  | { kind: "bg"; id: number }
  | { kind: "content"; id: number }
  | { kind: "overlay"; id: number }
  | { kind: "hud"; id: number };

const PANEL_RANK: Record<Panel["kind"], number> = {
  bg: 0,
  content: 1,
  overlay: 2,
  hud: 3,
};

export function orderVisiblePanels(panels: readonly Panel[]): Panel[] {
  const visible = panels.filter((p) => p.kind !== "bg");
  visible.sort((a, b) => PANEL_RANK[a.kind] - PANEL_RANK[b.kind]);
  return visible;
}
