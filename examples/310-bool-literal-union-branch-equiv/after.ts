export function resolvePolicy(flag: boolean | "auto" | "manual", fallback: boolean): boolean {
  if (typeof flag === "boolean") {
    return flag;
  }
  return flag === "auto" ? fallback : false;
}
