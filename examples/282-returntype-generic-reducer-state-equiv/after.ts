import { AppState } from "./store";

export function selectActiveOffset(state: AppState): number {
  let total: number = state.options.defaultSize;
  for (const entry of state.layout.panels) {
    if (!entry.hidden && entry.side === "left") {
      total = total + entry.size;
    }
  }
  return total;
}
