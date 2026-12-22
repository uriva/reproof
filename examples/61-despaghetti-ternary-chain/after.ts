interface Event {
  status: string;
  eventType: string;
  isError: boolean;
  errorMsg: string | null;
  fallbackMsg: string | null;
}

const DEFAULT_ERROR = "default error";

export const extractError = ({ status, eventType, isError, errorMsg, fallbackMsg }: Event): string | null =>
  status === "ERROR"
    ? errorMsg
    : eventType === "result" && isError
      ? errorMsg ?? DEFAULT_ERROR
      : eventType === "turn.failed"
        ? errorMsg
        : eventType === "error"
          ? errorMsg ?? fallbackMsg
          : null;
