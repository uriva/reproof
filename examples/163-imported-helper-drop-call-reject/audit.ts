import { createHash } from "node:crypto";

export function auditTag(x: string): string {
  return createHash("sha256").update(x).digest("hex").slice(0, 6);
}
