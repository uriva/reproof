const DEFAULT_SEP = ",";
let DEFAULT_PAD = 1;

enum WrapMode {
  Plain = "plain",
  Bracket = "bracket",
}

function formatSlice(
  items: string[],
  start = 0,
  end = items.length,
  sep = DEFAULT_SEP,
  mode = WrapMode.Plain,
  pad = DEFAULT_PAD,
): string {
  const joined = items.slice(start, end).join(sep);
  const count = end - start + pad;
  if (mode === WrapMode.Bracket) {
    return "[" + joined + "]#" + String(count);
  }
  return joined + "#" + String(count);
}

export function renderList(items: string[], start = 0, sep = DEFAULT_SEP): string {
  return formatSlice(items, start, items.length, sep);
}
