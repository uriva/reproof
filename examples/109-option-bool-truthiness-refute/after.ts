// Behaviour change: `flag != null` returns `true` for `flag = false`.
export function isEnabled(flag: boolean | null): boolean {
  if (flag != null) {
    return true;
  }
  return false;
}
