import { NOT_READY_ERROR, requirePresent, scaleOffset } from "./helpers/guard.js";

interface CounterHandle {
  count: number;
}

export function loadOrFail(handle: CounterHandle | null, offset: number): number {
  const ready = requirePresent(handle, NOT_READY_ERROR);
  return ready.count + scaleOffset(offset);
}
