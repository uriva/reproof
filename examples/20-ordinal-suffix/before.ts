export function getOrdinalSuffix(date: number): string {
  const lastTwoDigits = date % 100;
  return lastTwoDigits > 3 && lastTwoDigits < 21
    ? "th"
    : { 1: "st", 2: "nd", 3: "rd" }[date % 10] || "th";
}

export function getOrdinalInner(n: number): string {
  return n > 3 && n < 21 ? "th" : ["st", "nd", "rd"][(n % 10) - 1] || "th";
}

export function suffixes(day: number): string[] {
  return [getOrdinalSuffix(day), getOrdinalInner(day)];
}
