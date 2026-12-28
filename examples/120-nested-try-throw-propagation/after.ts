// Refactored nested try/catch by extracting the inner recovery helper while
// preserving exact throw propagation and error payload typing.
type PipelineResult =
  | { ok: true; value: number }
  | { ok: false; error: unknown };

function requirePositiveFactor(factor: number): number {
  if (factor <= 0) {
    throw new RangeError("invalid factor");
  }
  return factor;
}

function loadScaledOrDefault(load: () => number, factor: number, defaultValue: number): number {
  try {
    const base = load();
    return base * requirePositiveFactor(factor);
  } catch (inner) {
    if (inner instanceof Error) {
      return defaultValue;
    }
    throw inner;
  }
}

export function runPipeline(load: () => number, factor: number, defaultValue: number): PipelineResult {
  try {
    return { ok: true, value: loadScaledOrDefault(load, factor, defaultValue) + 1 };
  } catch (outer) {
    return { ok: false, error: outer };
  }
}
