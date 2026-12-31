export function detectWord(input: string): string {
  if (/^[a-z]+/.test(input)) return "word";
  return "none";
}
