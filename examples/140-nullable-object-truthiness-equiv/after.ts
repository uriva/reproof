import type { Connection } from "./connection.js";

export function isConnected(conn: Connection | null): boolean {
  return conn !== null;
}
