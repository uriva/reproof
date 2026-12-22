// Hermetic proof for judge whatsapp-parser.ts: single-line parse + ignored-prefix filter + foldLine step.
interface ParsedLine {
  sender: string;
  text: string;
}

interface ChatMsg {
  id: string;
  sender: string;
  text: string;
}

export function foldChatStep(
  messages: ChatMsg[],
  line: string,
  matchWa: (line: string) => ParsedLine | null,
  matchSimple: (line: string) => ParsedLine | null,
  toLower: (s: string) => string,
): ChatMsg[] {
  if (line === "") return messages;
  const wa = matchWa(line);
  if (wa !== null) {
    return [...messages, { id: `msg-${messages.length + 1}`, sender: wa.sender, text: wa.text }];
  }
  const simple = matchSimple(line);
  if (simple !== null) {
    const lower = toLower(simple.sender);
    if (!lower.startsWith("http") && !lower.startsWith("case") && !lower.startsWith("note")) {
      return [...messages, { id: `msg-${messages.length + 1}`, sender: simple.sender, text: simple.text }];
    }
  }
  if (messages.length > 0) {
    const last = messages[messages.length - 1];
    return [...messages.slice(0, -1), { id: last.id, sender: last.sender, text: `${last.text}\n${line}` }];
  }
  return messages;
}
