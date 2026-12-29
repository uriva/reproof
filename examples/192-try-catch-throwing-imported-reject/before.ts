import { riskyParse } from "./risky";

// Root has try/catch calling a throwing imported helper: must NOT silently abstract via TsWorld.
export function safeParse(raw: string): number {
  try {
    return riskyParse(raw);
  } catch {
    return -1;
  }
}
