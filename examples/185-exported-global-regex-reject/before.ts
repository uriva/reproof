export const STRIP_RE = /a/g;

export function stripLetters(s: string): string {
  return s.replace(STRIP_RE, "");
}
