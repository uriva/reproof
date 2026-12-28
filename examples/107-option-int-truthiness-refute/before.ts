// Regression: JS truthiness of `number | null` treats `0` as falsy, unlike `!= null`.
export function formatId(id: number | null): number {
  if (id) {
    return id + 1;
  }
  return -1;
}
