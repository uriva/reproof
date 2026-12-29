export function lookupYear(code: number, flag: boolean, shortMode: boolean): number {
  if (!flag) {
    return 2000;
  }
  switch (code) {
    case 1:
      return shortMode ? 1901 : 1911;
    case 2:
      return shortMode ? 1902 : 1912;
    case 3:
      return shortMode ? 1903 : 1913;
    case 4:
      return shortMode ? 1904 : 1914;
    default:
      return 2000;
  }
}
