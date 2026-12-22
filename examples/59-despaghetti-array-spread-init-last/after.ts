interface Msg {
  id: number;
  text: string;
}

const init = (xs: Msg[]): Msg[] => xs.slice(0, -1);
const last = (xs: Msg[]): Msg => xs[xs.length - 1];

export const appendToLast = (messages: Msg[], line: string): Msg[] =>
  messages.length === 0
    ? messages
    : [...init(messages), { ...last(messages), text: `${last(messages).text}\n${line}` }];
