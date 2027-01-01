export function normalizeMode(
  mode: boolean | "local-only" | undefined,
): true | false | "local-only" {
  if (mode === true || mode === "local-only") {
    return mode;
  }
  return "local-only";
}
