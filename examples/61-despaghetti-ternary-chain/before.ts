// Rules 003, 012: if-return cascade -> flat ternary chain (from declare extractErrorMessage).
interface Event {
  status: string;
  eventType: string;
  isError: boolean;
  errorMsg: string | null;
  fallbackMsg: string | null;
}

export function extractError(ev: Event): string | null {
  if (ev.status === "ERROR") return ev.errorMsg;
  if (ev.eventType === "result" && ev.isError) {
    if (ev.errorMsg !== null) return ev.errorMsg;
    return "default error";
  }
  if (ev.eventType === "turn.failed") return ev.errorMsg;
  if (ev.eventType === "error") return ev.errorMsg ?? ev.fallbackMsg;
  return null;
}
