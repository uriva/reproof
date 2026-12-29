import { UnhandledCaseError } from "./unhandledError";

export function formatEntry(raw: string, upper: boolean): string {
  if (raw === "__invalid__") {
    throw new UnhandledCaseError(raw as never);
  }
  return upper ? raw.toUpperCase() : raw;
}
