// Filter and sort a discriminated union by fixed kind order via indexOf.
type Panel =
  | { kind: "bg"; id: number }
  | { kind: "content"; id: number }
  | { kind: "overlay"; id: number }
  | { kind: "hud"; id: number };

const PANEL_ORDER: readonly Panel["kind"][] = ["bg", "content", "overlay", "hud"];

export function orderVisiblePanels(panels: readonly Panel[]): Panel[] {
  return panels
    .filter((p) => p.kind !== "bg")
    .sort((a, b) => PANEL_ORDER.indexOf(a.kind) - PANEL_ORDER.indexOf(b.kind));
}
