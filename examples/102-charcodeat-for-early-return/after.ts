export function isSimpleToken(text: string): boolean {
  if (text === "none" || text.length === 0) {
    return false;
  }
  const first = text.charCodeAt(0);
  if (
    first !== 95 &&
    !(first >= 65 && first <= 90) &&
    !(first >= 97 && first <= 122)
  ) {
    return false;
  }
  for (let i = 1; i < text.length; i++) {
    const ch = text.charCodeAt(i);
    const isDigit = ch >= 48 && ch <= 57;
    const isAlpha = (ch >= 65 && ch <= 90) || (ch >= 97 && ch <= 122);
    if (!isAlpha && !isDigit && ch !== 95) {
      return false;
    }
  }
  return true;
}
