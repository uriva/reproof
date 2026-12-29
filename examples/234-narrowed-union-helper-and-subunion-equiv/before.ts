type Ok = { kind: "ok"; value: number };
type Warn = { kind: "warn"; reason: string; code: number };
type Err = { kind: "err"; reason: string; fatal: boolean };
type Status = Ok | Warn | Err;
type Issue = Warn | Err;

function formatOk(o: Ok): string {
  return `OK:${o.value}`;
}

function formatReason(x: { reason: string }): string {
  return `R:${x.reason}`;
}

function formatIssue(e: Issue): string {
  return e.kind === "warn" ? `W:${e.code}:${formatReason(e)}` : `E:${e.fatal ? 1 : 0}:${formatReason(e)}`;
}

export function formatStatus(s: Status): string {
  switch (s.kind) {
    case "ok": {
      const alias = s;
      return formatOk(alias);
    }
    case "warn":
      return formatIssue(s);
    case "err":
      return formatIssue(s);
  }
}
