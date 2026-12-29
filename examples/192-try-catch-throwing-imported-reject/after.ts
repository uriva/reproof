import { riskyParse } from "./risky";

// Dropping try/catch would change behavior when riskyParse throws!
export function safeParse(raw: string): number {
  return riskyParse(raw);
}
