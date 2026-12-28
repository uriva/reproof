// Regression: JS truthiness of `string | null` treats `""` as falsy, unlike `!= null`.
export function displayLabel(label: string | null): string {
  if (label) {
    return label;
  }
  return "empty";
}
