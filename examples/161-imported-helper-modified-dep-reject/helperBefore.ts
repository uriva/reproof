import { createHash } from "node:crypto";
import { SALT_TAG } from "./saltBefore";

export function computeTag(value: string): string {
  return createHash("sha256").update(`${SALT_TAG}:${value}`).digest("hex").slice(0, 6);
}
