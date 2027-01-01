class SubA extends Error {
  constructor(msg: string) {
    super(msg);
  }
}

export function failWith(msg: string): string {
  if (msg.length === 0) {
    throw new SubA("empty");
  }
  return msg;
}
