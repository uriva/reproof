type Reducer<S = any> = (state: S | undefined) => S;
type LayoutState = { width: number; height: number };

declare const layoutReducer: Reducer<LayoutState>;
type RootState = { layout: ReturnType<typeof layoutReducer> };

export function totalArea(state: RootState): number {
  return state.layout.width * state.layout.height;
}
