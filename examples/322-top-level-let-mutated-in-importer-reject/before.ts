import { sharedTags } from "./shared";

export function touchAndCount(tag: string): number {
  sharedTags.push(tag);
  return sharedTags.length;
}
