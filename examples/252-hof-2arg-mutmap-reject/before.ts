export function filterWithMutMap(xs: string[]): number {
  const seen: Record<string, number> = Object.create(null);
  const kept = xs.filter((el, idx) => {
    seen[el] = idx + 1;
    return idx >= 0;
  });
  return (seen["a"] ?? 0) + kept.length;
}
