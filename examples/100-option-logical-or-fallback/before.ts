// Verifies JS truthiness semantics for `||` when the left operand is Option T.
export interface Settings {
  label: string;
  limit: number;
}

export function resolveFallback(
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
): { label: string; limit: number; active: boolean; mapped: number } {
  const chosenText = text || fallbackText;
  const chosenCount = count || fallbackCount;
  const chosenEnabled = enabled || fallbackEnabled;
  const chosenSettings = settings || fallbackSettings;
  const chosenFn = transform || fallbackTransform;
  return {
    label: chosenText === "" ? chosenSettings.label : chosenText,
    limit: chosenCount + chosenSettings.limit,
    active: chosenEnabled,
    mapped: chosenFn(chosenCount),
  };
}
