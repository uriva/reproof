import { AppState } from "./store";
import { PanelEntry } from "./layoutSlice";

export function selectActiveOffset(state: AppState): number {
  const panels = state.layout.panels;
  const fallback = state.options.defaultSize;
  return panels.reduce((total: number, entry: PanelEntry): number => {
    if (entry.side === "left" && !entry.hidden) {
      return total + entry.size;
    }
    return total;
  }, fallback);
}
