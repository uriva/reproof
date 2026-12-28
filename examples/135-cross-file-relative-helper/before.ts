interface CounterHandle {
  count: number;
}

export function loadOrFail(handle: CounterHandle | null, offset: number): number {
  if (!handle) {
    throw new Error("Not initialized.");
  }
  return handle.count + (offset * 2 + 1);
}
