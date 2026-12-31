// Without alias tracking, a naive model would falsely prove this equals `return [...xs]`.
export function sortAliased(xs: readonly number[]): number[] {
  return [...xs];
}
