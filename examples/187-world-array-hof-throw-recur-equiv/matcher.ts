import type { PatternSpec } from "./patternTypes";

export function matchesPattern(value: string, spec: PatternSpec): boolean {
  if (Array.isArray(spec)) {
    return spec.some((item) => matchesPattern(value, item));
  }
  if (typeof spec === "string") {
    if (spec === "") throw new Error("Empty pattern is not allowed");
    return value.includes(spec);
  }
  return value.includes(spec.pattern);
}
