class CodedError extends Error {
  code: number;
  constructor(msg: string, code: number) {
    super(msg);
    this.code = code;
  }
}

export function failCoded(msg: string): string {
  const err = new CodedError(msg, 400);
  throw err;
}
