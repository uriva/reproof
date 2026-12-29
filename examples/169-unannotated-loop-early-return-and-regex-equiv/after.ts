const PREFIX_LIST = [">=", "<=", ">", "<", "~", "^"];
const WILD_RE = /[x*]/i;
const SEGMENT_SYMBOLS = ["*", "^", "~"];

function isWildSegment(part?: string): boolean {
  return part === "x" || part === "X" || part === "*";
}

export function classifyPrefix(raw: string) {
  const text = raw.trim();

  if (text === "*" || text === "") return "*";

  const hit = PREFIX_LIST.find((p) => text.startsWith(p));
  if (hit) return hit;

  if (WILD_RE.test(text)) {
    const parts = text.split(".");
    const idx = SEGMENT_SYMBOLS.findIndex((_, i) => isWildSegment(parts[i]));
    if (idx !== -1) return SEGMENT_SYMBOLS[idx];
  }

  if (+text[0] < 10) return "";
  return null;
}
