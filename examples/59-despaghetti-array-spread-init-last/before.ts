// Rules 011, 016: manual index/slice arithmetic -> array spread + semantic init/last (from foldLine).
interface Msg {
  id: number;
  text: string;
}

export function appendToLast(messages: Msg[], line: string): Msg[] {
  if (messages.length === 0) return messages;
  const last = messages[messages.length - 1];
  return messages.slice(0, -1).concat([{ id: last.id, text: `${last.text}\n${line}` }]);
}
