// Boxing a nullable `string | undefined` (Option String) into `Record<string, unknown>`
// must be rejected so null vs undefined conflation cannot sneak through.
export function buildMeta(label: string | undefined): Record<string, unknown> {
  return {
    tag: "meta",
    label,
  };
}
