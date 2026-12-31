const RULES: readonly (readonly [string, RegExp])[] = [
  ["digit", /\d/g],
];

export function detectDigit(input: string): string {
  for (const [label, pattern] of RULES) {
    if (pattern.test(input)) return label;
  }
  return "none";
}
