export const STRIP_RE = /a/g;

export function stripLetters(s: string): string {
  const out = s.replace(STRIP_RE, "");
  return out;
}
