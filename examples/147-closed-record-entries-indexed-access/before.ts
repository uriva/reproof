export interface TransportConfig {
  settings: {
    label?: string;
    limits?: {
      timeoutMs?: number;
      maxRetries?: number;
      idleMs?: number;
    };
  };
}

const isNil = (v: unknown): v is null | undefined => typeof v === "undefined" || v === null;
const isObject = (v: unknown): v is object => !isNil(v) && typeof v === "object";

export function buildLimitOptions(settings: Required<TransportConfig>["settings"]) {
  if (!isObject(settings.limits)) {
    return {};
  }
  const keyMap: Record<keyof NonNullable<TransportConfig["settings"]["limits"]>, string> = {
    timeoutMs: "net.timeout_ms",
    maxRetries: "net.max_retries",
    idleMs: "net.idle_ms",
  };
  const out = {};
  for (const [k, v] of Object.entries(settings.limits)) {
    const mapped = keyMap[k];
    if (mapped === undefined) {
      continue;
    }
    out[mapped] = v;
  }
  return out;
}
