// Bug: overlay and hud ranks are swapped.
type Panel =
  | { kind: "bg"; id: number }
  | { kind: "content"; id: number }
  | { kind: "overlay"; id: number }
  | { kind: "hud"; id: number };

const PANEL_RANK: Record<Panel["kind"], number> = {
  bg: 0,
  content: 1,
  overlay: 3,
  hud: 2,
};

export function orderPanels(panels: readonly Panel[]): Panel[] {
  return [...panels].sort((a, b) => PANEL_RANK[a.kind] - PANEL_RANK[b.kind]);
}
