import { PREFIX } from "./prefixAfter";

export function tagStrict(raw: string): string {
  if (raw === "") throw new Error("empty");
  return PREFIX + raw;
}
