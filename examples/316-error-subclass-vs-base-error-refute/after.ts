export function failWith(msg: string): string {
  if (msg.length === 0) {
    throw new Error("empty");
  }
  return msg;
}
