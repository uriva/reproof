import { StateReducer } from "./toolkitBarrel";

export type OptionsSliceState = {
  defaultSize: number;
  includeHidden: boolean;
};

const initialOptions: OptionsSliceState = { defaultSize: 20, includeHidden: false };

export const optionsReducer: StateReducer<OptionsSliceState> = (state = initialOptions) => state;
