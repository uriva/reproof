export function wrapMatches(raw: string): string {
  return raw.replaceAll("a", "$&");
}
