interface ParsedLine {
  sender: string;
  text: string;
}

interface ChatMsg {
  id: string;
  sender: string;
  text: string;
}

const IGNORED_SIMPLE_PREFIXES: string[] = ["http", "case", "note"];

const parseSimpleLine = (
  line: string,
  matchSimple: (l: string) => ParsedLine | null,
  toLower: (s: string) => string,
): ParsedLine | null => {
  const simple = matchSimple(line);
  if (simple === null) return null;
  const lower = toLower(simple.sender);
  return IGNORED_SIMPLE_PREFIXES.some((prefix) => lower.startsWith(prefix)) ? null : simple;
};

export const foldChatStep = (
  messages: ChatMsg[],
  line: string,
  matchWa: (line: string) => ParsedLine | null,
  matchSimple: (line: string) => ParsedLine | null,
  toLower: (s: string) => string,
): ChatMsg[] => {
  if (line === "") return messages;
  const parsed = matchWa(line) ?? parseSimpleLine(line, matchSimple, toLower);
  return parsed !== null
    ? [...messages, { id: `msg-${messages.length + 1}`, sender: parsed.sender, text: parsed.text }]
    : messages.length === 0
      ? messages
      : [
          ...messages.slice(0, -1),
          {
            ...messages[messages.length - 1],
            text: `${messages[messages.length - 1].text}\n${line}`,
          },
        ];
};
