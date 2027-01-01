export interface FormatOpts {
  base?: number;
  label: string | undefined;
  step?: number;
  total?: number;
  uppercase?: boolean;
}

interface HelperOpts {
  scale?: number;
  prefix?: string;
}

function formatScaled({ scale = 2, prefix: tag = "v" }: HelperOpts = {}, value: number): string {
  return tag + ":" + String(value * scale);
}

export function buildSummary(opts: FormatOpts): string {
  const { base = 0, label: localLabel = "item", uppercase = false } = opts;
  let { step = 1, total = step + 1 } = opts;
  total = total + base + step;
  const body = formatScaled({ scale: 2, prefix: localLabel }, total);
  return uppercase ? body.toUpperCase() : body;
}
