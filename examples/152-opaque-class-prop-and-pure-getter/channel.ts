export class RawHandle {
  public readonly tag: string = "raw";
}

export class ChannelWrapper {
  constructor(public readonly handle: RawHandle) {}

  public get rawHandle() {
    return this.handle;
  }
}

export const NOT_READY = "channel not initialized";

export function requirePresent<T>(value: T | null | undefined, message: string): T {
  if (!value) {
    throw new Error(message);
  }
  return value;
}
