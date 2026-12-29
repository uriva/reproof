function findBalancedClose(text: string): number | undefined {
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (ch === "(" || ch === "[") {
      depth++;
    } else if (ch === ")" || ch === "]") {
      if (depth === 0) {
        return i;
      }
      depth--;
    } else if ((ch === "," && depth === 0) || ch === "/") {
      return;
    }
  }
}

export function trimBalancedTail(text: string, count: number): string | undefined {
  const idx = findBalancedClose(text);
  if (idx === undefined) {
    return;
  }
  let rest = text.slice(idx + 1);
  for (let left = count - 1; left > 0; left--) {
    rest = rest.trimStart();
    if (!rest.startsWith(")")) {
      return;
    }
    rest = rest.slice(1);
  }
  return rest;
}
