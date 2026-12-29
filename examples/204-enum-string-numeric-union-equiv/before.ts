enum LineKind {
  ADD = "add",
  DEL = "del",
  CTX = "ctx",
}

const enum AccessMask {
  NONE = 0,
  READ = 1 << 0,
  WRITE = 1 << 1,
  RW = READ | WRITE,
}

type PatchEntry =
  | { kind: LineKind.ADD; text: string }
  | { kind: LineKind.DEL; text: string }
  | { kind: LineKind.CTX; text: string };

export function summarizePatch(entry: PatchEntry, flags: AccessMask): string {
  if (flags === AccessMask.NONE) return "";
  if (entry.kind === LineKind.ADD) {
    return flags === AccessMask.RW ? "+" + entry.text : entry.text;
  }
  if (entry.kind === LineKind.DEL) {
    return "-" + entry.text;
  }
  return " " + entry.text;
}
