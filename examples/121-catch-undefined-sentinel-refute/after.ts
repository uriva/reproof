// Buggy refactor: conflates a caught `undefined` error with "no error thrown".
export function executeWithGuard(run: () => unknown): { ok: boolean; value?: unknown; error?: unknown } {
  let caught: unknown = undefined;
  let value: unknown = undefined;
  try {
    value = run();
  } catch (err) {
    caught = err;
  }
  if (caught !== undefined) {
    return { ok: false, error: caught };
  }
  return { ok: true, value };
}
