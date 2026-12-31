export function detectDigit(input: string): string {
  if (/\d/.test(input)) return "digit";
  return "none";
}
