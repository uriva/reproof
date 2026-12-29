type Ok = { kind: "ok"; value: number };
type Warn = { kind: "warn"; reason: string; code: number };
type Err = { kind: "err"; reason: string; fatal: boolean };
type Status = Ok | Warn | Err;

export function formatStatus(s: Status): string {
  if (s.kind === "ok") return `OK:${s.value}`;
  if (s.kind === "warn") return `W:${s.code}:R:${s.reason}`;
  return `E:${s.fatal ? 1 : 0}:R:${s.reason}`;
}
