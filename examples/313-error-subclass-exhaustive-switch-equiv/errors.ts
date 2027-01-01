export class ExhaustiveCaseError extends Error {
  public constructor(value: never, options?: ErrorOptions) {
    super(`Unexpected case: ${value as string}`, options);
    this.name = "ExhaustiveCaseError";
  }
}
