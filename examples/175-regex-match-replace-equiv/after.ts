const ALPHA_RE = /^[a-z]+/i;
const SPACE_RE = /\s+/g;

function normalizeMatch(m: RegExpMatchArray): string | undefined {
  const head = m[0];
  return head === undefined ? undefined : head.replace(SPACE_RE, "");
}

export function extractNormalizedTag(text: string): string | undefined {
  const m = text.trim().match(ALPHA_RE);
  return m ? normalizeMatch(m) : undefined;
}
