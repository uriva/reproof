class DetailedError extends Error {
  constructor(msg: string, options?: ErrorOptions) {
    super(msg, options);
    this.name = "DetailedError";
  }
}

export function failWithCause(msg: string): string {
  const err = new DetailedError(msg, { cause: "root" });
  throw err;
}
