const DEFAULT_SEP = ",";
let DEFAULT_PAD = 1;

enum WrapMode {
  Plain = "plain",
  Bracket = "bracket",
}

function formatSlice(
  items: string[],
  start: number = 0,
  end: number = items.length,
  sep: string = DEFAULT_SEP,
  mode: string = WrapMode.Plain,
  pad: number = DEFAULT_PAD,
): string {
  const joined = items.slice(start, end).join(sep);
  const count = end - start + pad;
  return mode === WrapMode.Bracket
    ? "[" + joined + "]#" + String(count)
    : joined + "#" + String(count);
}

export function renderList(items: string[], start?: number, sep?: string): string {
  const s = start ?? 0;
  const d = sep ?? DEFAULT_SEP;
  return formatSlice(items, s, items.length, d, WrapMode.Plain, DEFAULT_PAD);
}
