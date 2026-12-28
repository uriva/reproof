// Nested try/catch and helper-propagated throw equivalence:
// inner catch recovers Error instances and rethrows non-Error payloads,
// while outer try/catch wraps the outcome in a discriminated union.
type PipelineResult =
  | { ok: true; value: number }
  | { ok: false; error: unknown };

function stepScale(load: () => number, factor: number): number {
  const base = load();
  if (factor <= 0) {
    throw new RangeError("invalid factor");
  }
  return base * factor;
}

export function runPipeline(load: () => number, factor: number, defaultValue: number): PipelineResult {
  try {
    let computed = defaultValue;
    try {
      computed = stepScale(load, factor);
    } catch (inner) {
      if (inner instanceof Error) {
        computed = defaultValue;
      } else {
        throw inner;
      }
    }
    return { ok: true, value: computed + 1 };
  } catch (outer) {
    return { ok: false, error: outer };
  }
}
