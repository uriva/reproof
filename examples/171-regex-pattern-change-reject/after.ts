const TAG_RE = /[a-z]+/;

export function matchesTag(s: string): boolean {
  return TAG_RE.test(s);
}
