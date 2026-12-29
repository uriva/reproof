// Renaming a shorthand key in `Record<string, unknown>` changes the map key and must fail.
export function makeBlock(body: string): Record<string, unknown> {
  return {
    tag: "note",
    body,
  };
}
