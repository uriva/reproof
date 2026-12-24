export const compareAndFormat = (a: string, b: string, sep: string): string =>
  a < b
    ? a.split(sep).join("|")
    : a <= b
      ? a.split(sep).join("-")
      : b.split(sep).join("|");
