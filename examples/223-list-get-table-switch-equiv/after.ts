const SHORT_YEARS = [1901, 1902, 1903, 1904];
const LONG_YEARS = [1911, 1912, 1913, 1914];

export function lookupYear(code: number, flag: boolean, shortMode: boolean): number {
  if (!flag) {
    return 2000;
  }
  const table = shortMode ? SHORT_YEARS : LONG_YEARS;
  return table[code - 1] ?? 2000;
}
