export const CLIENT_NOT_READY = "Client not initialized.";

export function assertReady<T>(
  instance: T | null | undefined,
  errorMessage: string,
): T {
  if (!instance) {
    throw new Error(errorMessage);
  }
  return instance;
}
