export function isMissingLabel<T extends { label: string | null }>(b: T | null): boolean {
  return b?.label === undefined;
}
