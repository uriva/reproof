// Rejection: JS truthiness of an opaque imported type is unknown (it could alias string/number/boolean).
import type { ExternalToken } from "./token.js";

export function hasToken(token: ExternalToken | null): boolean {
  if (token) {
    return true;
  }
  return false;
}
