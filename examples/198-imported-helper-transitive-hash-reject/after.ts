import { tagStrict } from "./helperAfter";

export function tagAll(items: string[]): string[] {
  return items.map((item) => tagStrict(item));
}
