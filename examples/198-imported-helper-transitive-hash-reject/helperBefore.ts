import { PREFIX } from "./prefixBefore";

export function tagStrict(raw: string): string {
  if (raw === "") throw new Error("empty");
  return PREFIX + raw;
}
