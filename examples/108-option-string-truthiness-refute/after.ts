// Behaviour change: `label != null` keeps `""` instead of falling back to `"empty"`.
export function displayLabel(label: string | null): string {
  if (label != null) {
    return label;
  }
  return "empty";
}
