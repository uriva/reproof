import { createHash } from "node:crypto";
import { DIGEST_SALT } from "./salt";

export function shortDigest(payload: string): string {
  return createHash("sha256")
    .update(`${DIGEST_SALT}:${payload}`)
    .digest("hex")
    .slice(0, 8)
    .toUpperCase();
}

export function buildApprovalLine(payload: string): string {
  const code = shortDigest(payload);
  return `Confirm ${code}`;
}
