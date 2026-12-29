import { auditTag } from "./audit";

export function passthrough(x: string): string {
  auditTag(x);
  return x;
}
