const RULES: readonly (readonly [string, RegExp])[] = [
  ["beta", /bar/i],
  ["alpha", /foo/i],
];

export function detectToken(input: string): string {
  for (const [label, pattern] of RULES) {
    if (pattern.test(input)) return label;
  }
  return "none";
}
