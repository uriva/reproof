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
  if (flags === 0) return "";
  switch (entry.kind) {
    case LineKind.ADD:
      return flags === 3 ? "+" + entry.text : entry.text;
    case LineKind.DEL:
      return "-" + entry.text;
    case LineKind.CTX:
      return " " + entry.text;
  }
}
