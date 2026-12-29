import { computeTag } from "./helperAfter";

export function tagItem(name: string): string {
  return `tag:${computeTag(name)}`;
}
