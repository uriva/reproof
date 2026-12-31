export function sortNullable(xs: readonly (number | undefined)[]): (number | undefined)[] {
  return xs.slice().sort((a, b) => (a ?? 0) - (b ?? 0));
}
