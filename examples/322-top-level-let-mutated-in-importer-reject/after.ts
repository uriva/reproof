import { sharedTags } from "./shared";

export function touchAndCount(tag: string): number {
  sharedTags.push(tag);
  const n = sharedTags.length;
  return n;
}
