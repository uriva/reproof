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

const LIMIT_KEYS: Record<keyof NonNullable<TransportConfig["settings"]["limits"]>, string> = {
  timeoutMs: "net.timeout_ms",
  maxRetries: "net.max_retries",
  idleMs: "net.idle_ms",
};

function mapLimits(
  limits: TransportConfig["settings"]["limits"] | undefined,
): Record<string, any> {
  if (!isObject(limits)) {
    return {};
  }
  const out: Record<string, any> = {};
  for (const [k, v] of Object.entries(limits)) {
    const mapped = LIMIT_KEYS[k];
    if (mapped !== undefined) {
      out[mapped] = v;
    }
  }
  return out;
}

export function buildLimitOptions(settings: Required<TransportConfig>["settings"]) {
  return mapLimits(settings.limits);
}
