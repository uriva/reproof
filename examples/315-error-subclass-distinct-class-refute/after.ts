class SubB extends Error {
  constructor(msg: string) {
    super(msg);
  }
}

export function failWith(msg: string): string {
  if (msg.length === 0) {
    throw new SubB("empty");
  }
  return msg;
}
