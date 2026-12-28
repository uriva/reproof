// Semantic regression: replacing an explicit boolean failure flag with an
// `undefined` error sentinel breaks when the callback throws `undefined`.
export function executeWithGuard(run: () => unknown): { ok: boolean; value?: unknown; error?: unknown } {
  let failed = false;
  let caught: unknown = undefined;
  let value: unknown = undefined;
  try {
    value = run();
  } catch (err) {
    failed = true;
    caught = err;
  }
  if (failed) {
    return { ok: false, error: caught };
  }
  return { ok: true, value };
}
