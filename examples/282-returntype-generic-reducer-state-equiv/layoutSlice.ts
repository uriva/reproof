import { StateReducer } from "./toolkitBarrel";

export type PanelEntry = {
  side: "left" | "right";
  hidden: boolean;
  size: number;
};

export type LayoutSliceState = {
  width: number;
  height: number;
  panels: ReadonlyArray<PanelEntry>;
};

const initialLayout: LayoutSliceState = { width: 0, height: 0, panels: [] };

export const layoutReducer: StateReducer<LayoutSliceState> = (state = initialLayout) => state;
