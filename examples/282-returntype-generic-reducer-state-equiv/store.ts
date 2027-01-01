import { layoutReducer } from "./layoutSlice";
import { optionsReducer } from "./optionsSlice";

export type AppState = {
  layout: ReturnType<typeof layoutReducer>;
  options: ReturnType<typeof optionsReducer>;
};
