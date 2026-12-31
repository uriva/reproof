const RULES = [
  { label: "word", pattern: /[a-z]+/y },
];

export function detectWord(input: string): string {
  for (const rule of RULES) {
    if (rule.pattern.test(input)) return rule.label;
  }
  return "none";
}
