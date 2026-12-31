const CORE_RE = /^core[_-]/i;

const TAG_RULES: ReadonlyArray<readonly [string, RegExp, RegExp?]> = [
  ["core", CORE_RE, /\.core$/i],
  ["util", /^util[_-]/i],
  ["test", /^test[_-]/i, /\.spec$/i],
];

export function classifyTag(label: string, ext: string): string {
  for (const [tag, primary, fallback] of TAG_RULES) {
    if (primary.test(label) || (fallback !== undefined && fallback.test(ext))) {
      return tag;
    }
  }
  return "misc";
}
