// Array.join + default parameters + conditional push -> array literal + .filter(Boolean).join().
export const formatSummary = (
  moved: number,
  failed = 0,
  updated = 0,
): string =>
  moved === 0
    ? "Nothing moved."
    : [
        `Moved ${moved}.`,
        failed > 0 ? `Failed ${failed}.` : "",
        updated > 0 ? `Updated ${updated}.` : "",
      ].filter(Boolean).join(" ");
