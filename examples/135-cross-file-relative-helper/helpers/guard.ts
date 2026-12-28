export const NOT_READY_ERROR = "Not initialized.";

export function requirePresent<T>(
  value: T | null | undefined,
  message: string,
): T {
  if (!value) {
    throw new Error(message);
  }
  return value;
}

export function scaleOffset(n: number): number {
  return n * 2 + 1;
}
