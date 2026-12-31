const CORE_RE = /^core[_-]/i;

export function classifyTag(label: string, ext: string): string {
  if (CORE_RE.test(label) || /\.core$/i.test(ext)) return "core";
  if (/^util[_-]/i.test(label)) return "util";
  if (/^test[_-]/i.test(label) || /\.spec$/i.test(ext)) return "test";
  return "misc";
}
