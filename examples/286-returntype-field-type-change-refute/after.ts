type Reducer<S = any> = (state: S | undefined) => S;
type MetricState = { scale: number; offset: number };

declare const metricReducer: Reducer<MetricState>;
type RootState = { metrics: ReturnType<typeof metricReducer> };

export function readScale(state: RootState): number {
  return state.metrics.scale;
}
