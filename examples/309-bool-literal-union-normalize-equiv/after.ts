export interface FetchConfig {
  mode?: boolean | "local-only";
}

export function normalizeMode(
  mode: FetchConfig["mode"],
): true | false | "local-only" {
  if (mode !== true && mode !== false && mode !== "local-only") {
    return "local-only";
  }
  return mode;
}
