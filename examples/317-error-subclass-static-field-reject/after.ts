class StatefulError extends Error {
  static count = 0;
  constructor(msg: string) {
    super(msg);
  }
}

export function failAlways(msg: string): string {
  const err = new StatefulError(msg);
  throw err;
}
