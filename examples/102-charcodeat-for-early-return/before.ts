// Pure .charCodeAt() with IEEE-754 NaN comparisons + early return inside
// an indexed for-loop.
export function isSimpleToken(text: string): boolean {
  if (text === "none" || text.length === 0) {
    return false;
  }
  const first = text.charCodeAt(0);
  if (
    Number.isNaN(first) ||
    !(
      (first >= 65 && first <= 90) ||
      (first >= 97 && first <= 122) ||
      first === 95
    )
  ) {
    return false;
  }
  for (let i = 1; i < text.length; i++) {
    const ch = text.charCodeAt(i);
    if (
      !(
        (ch >= 65 && ch <= 90) ||
        (ch >= 97 && ch <= 122) ||
        (ch >= 48 && ch <= 57) ||
        ch === 95
      )
    ) {
      return false;
    }
  }
  return true;
}
