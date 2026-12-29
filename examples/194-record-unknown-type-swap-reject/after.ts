export function makeEntry(tag: string, rank: number): Record<string, unknown> {
  return {
    tag,
    rank,
    code: 1,
  };
}
