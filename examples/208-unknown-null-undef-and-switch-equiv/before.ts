export function normalizeChoice(raw: unknown, items: string[], maybeTag?: string): string | undefined {
  if (raw === null) return "null-val";
  if (raw === undefined) return;
  let score = 0;
  for (const item of items) {
    switch (item.trimStart().trimEnd()) {
      case "a":
        score += 1;
        break;
      case "b":
        score += 2;
        break;
      default:
        break;
    }
  }
  if (maybeTag === null || maybeTag === undefined) {
    return score > 0 ? "some" : undefined;
  }
  if (!!maybeTag) {
    switch (maybeTag) {
      case "x":
        return "ex";
      default:
        return maybeTag;
    }
  }
  return;
}
