import type { Connection } from "./connection.js";

export function isConnected(conn: Connection | null): boolean {
  if (!conn) {
    return false;
  }
  return true;
}
