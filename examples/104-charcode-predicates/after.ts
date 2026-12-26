// Inline charCodeAt range checks -> pure helper predicates specialized for charCodeAt.
// After: pure (ch: number) helpers (including helper-to-helper calls) monomorphized to Option Int.
const isAlpha = (ch: number) =>
  (ch >= 65 && ch <= 90) || (ch >= 97 && ch <= 122);
const isDigit = (ch: number) => ch >= 48 && ch <= 57;
const isIdentStart = (ch: number) => isAlpha(ch) || ch === 95 || ch === 36;

export function isValidIdentifier(name: string): boolean {
  if (name === "default" || name.length === 0) return false;
  if (!isIdentStart(name.charCodeAt(0))) return false;
  for (let i = 1; i < name.length; i++) {
    const ch = name.charCodeAt(i);
    if (!isIdentStart(ch) && !isDigit(ch)) return false;
  }
  return true;
}
