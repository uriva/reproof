import { computeTag } from "./helperBefore";

export function tagItem(name: string): string {
  return `tag:${computeTag(name)}`;
}
