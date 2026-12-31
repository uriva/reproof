type Channel = "front" | "back" | "inner" | "unknown";

export function detectChannel(name: string): Channel {
  if (/^front[_-]/i.test(name)) return "front";
  if (/^back[_-]/i.test(name)) return "back";
  if (/^in(?:ner)?[_-]/i.test(name)) return "inner";
  return "unknown";
}
