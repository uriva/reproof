export function buildMeta(label: string | undefined): Record<string, unknown> {
  const tag = "meta";
  return {
    tag,
    label,
  };
}
