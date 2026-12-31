type Panel =
  | { kind: "bg"; id: number }
  | { kind: "content"; id: number }
  | { kind: "overlay"; id: number }
  | { kind: "hud"; id: number };

const PANEL_ORDER: readonly Panel["kind"][] = ["bg", "content", "overlay", "hud"];

export function orderPanels(panels: readonly Panel[]): Panel[] {
  return [...panels].sort(
    (a, b) => PANEL_ORDER.indexOf(a.kind) - PANEL_ORDER.indexOf(b.kind),
  );
}
