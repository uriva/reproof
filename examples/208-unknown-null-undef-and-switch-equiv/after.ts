function scoreItem(raw: string): number {
  const s = raw.trimStart().trimEnd();
  if (s === "a") return 1;
  if (s === "b") return 2;
  return 0;
}

export function normalizeChoice(raw: unknown, items: string[], maybeTag?: string): string | undefined {
  if (raw === null) return "null-val";
  if (raw === undefined) return undefined;
  let score = 0;
  for (const item of items) {
    score += scoreItem(item);
  }
  if (maybeTag === null || maybeTag === undefined) {
    if (score > 0) return "some";
    return;
  }
  if (!maybeTag) return undefined;
  return maybeTag === "x" ? "ex" : maybeTag;
}
