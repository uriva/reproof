export class UnhandledCaseError extends Error {
  constructor(value: never) {
    super(`Unhandled case: ${String(value)}`);
  }
}
