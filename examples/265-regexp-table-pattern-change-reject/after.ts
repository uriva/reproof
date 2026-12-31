const RULES: readonly (readonly [string, RegExp])[] = [
  ["alpha", /^foo/],
  ["beta", /^bar/i],
];

export function detectPrefix(input: string): string {
  for (const [label, pattern] of RULES) {
    if (pattern.test(input)) return label;
  }
  return "none";
}
