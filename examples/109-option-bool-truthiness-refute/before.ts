// Regression: JS truthiness of `boolean | null` treats `false` as falsy, unlike `!= null`.
export function isEnabled(flag: boolean | null): boolean {
  if (flag) {
    return true;
  }
  return false;
}
