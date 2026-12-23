// Array.join + default parameters + conditional push -> array literal + .filter(Boolean).join().
export function formatSummary(
  moved: number,
  failed = 0,
  updated = 0,
): string {
  if (moved === 0) return "Nothing moved.";
  const parts = [`Moved ${moved}.`];
  if (failed > 0) parts.push(`Failed ${failed}.`);
  if (updated > 0) parts.push(`Updated ${updated}.`);
  return parts.join(" ");
}
