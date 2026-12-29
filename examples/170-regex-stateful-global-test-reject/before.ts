const DIGIT_GLOBAL_RE = /\d/g;

export function hasDigit(s: string): boolean {
  return DIGIT_GLOBAL_RE.test(s);
}
