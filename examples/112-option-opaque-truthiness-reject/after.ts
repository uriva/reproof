import type { ExternalToken } from "./token.js";

export function hasToken(token: ExternalToken | null): boolean {
  return token !== null;
}
