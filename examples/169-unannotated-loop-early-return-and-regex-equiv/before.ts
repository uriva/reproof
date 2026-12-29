export function classifyPrefix(raw: string) {
  const prefixes = [">=", "<=", ">", "<", "~", "^"];
  const text = raw.trim();

  if (text === "*" || text === "") return "*";
  if (text[0] === "~" || text[0] === "^") return text[0];
  for (const p of prefixes) {
    if (text.startsWith(p)) return p;
  }
  if (/[x*]/i.test(text)) {
    const parts = text.split(".");
    const isWild = (part?: string) => part === "x" || part === "X" || part === "*";
    if (isWild(parts[0])) return "*";
    if (isWild(parts[1])) return "^";
    if (isWild(parts[2])) return "~";
  }
  if (+text[0] < 10) return "";
  return null;
}
