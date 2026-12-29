import { createHash } from "node:crypto";

export function stampValue(x: string): string {
  return createHash("sha256").update(x).digest("hex").slice(0, 6);
}
