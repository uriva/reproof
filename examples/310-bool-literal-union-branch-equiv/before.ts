export function resolvePolicy(flag: boolean | "auto" | "manual", fallback: boolean): boolean {
  if (flag === false) return false;
  if (flag === true) return true;
  if (flag === "auto") return fallback;
  return false;
}
