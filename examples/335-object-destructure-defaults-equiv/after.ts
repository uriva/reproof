export interface FormatOpts {
  base?: number;
  label: string | undefined;
  step?: number;
  total?: number;
  uppercase?: boolean;
}

export function buildSummary(opts: FormatOpts): string {
  const base = opts.base ?? 0;
  const localLabel = opts.label === undefined ? "item" : opts.label;
  const uppercase = opts.uppercase ?? false;
  const step = opts.step ?? 1;
  const total = (opts.total ?? step + 1) + base + step;
  const body = localLabel + ":" + String(total * 2);
  return uppercase ? body.toUpperCase() : body;
}
