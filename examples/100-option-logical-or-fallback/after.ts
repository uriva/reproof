export interface Settings {
  label: string;
  limit: number;
}

export const resolveFallback = (
  text: string | null,
  fallbackText: string,
  count: number | null,
  fallbackCount: number,
  enabled: boolean | null,
  fallbackEnabled: boolean,
  settings: Settings | null,
  fallbackSettings: Settings,
  transform: ((n: number) => number) | null,
  fallbackTransform: (n: number) => number,
): { label: string; limit: number; active: boolean; mapped: number } => {
  const chosenText =
    text !== null && text !== "" ? text : fallbackText;
  const chosenCount =
    count !== null && count !== 0 ? count : fallbackCount;
  const chosenEnabled =
    enabled !== null && enabled ? true : fallbackEnabled;
  const chosenSettings = settings !== null ? settings : fallbackSettings;
  const chosenFn = transform !== null ? transform : fallbackTransform;
  return {
    label: chosenText === "" ? chosenSettings.label : chosenText,
    limit: chosenCount + chosenSettings.limit,
    active: chosenEnabled,
    mapped: chosenFn(chosenCount),
  };
};
