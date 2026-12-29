export function makeBlock(body: string): Record<string, unknown> {
  const text = body;
  return {
    tag: "note",
    text,
  };
}
