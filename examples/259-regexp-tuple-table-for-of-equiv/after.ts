type Channel = "front" | "back" | "inner" | "unknown";

const CHANNEL_RULES: readonly (readonly [Channel, RegExp])[] = [
  ["front", /^front[_-]/i],
  ["back", /^back[_-]/i],
  ["inner", /^in(?:ner)?[_-]/i],
];

export function detectChannel(name: string): Channel {
  for (const [result, pattern] of CHANNEL_RULES) {
    if (pattern.test(name)) return result;
  }
  return "unknown";
}
