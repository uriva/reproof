const BLOCKED_SUFFIXES: string[] = [
  ".localhost",
  ".local",
  ".internal",
  ".home.arpa",
];

export const isBlockedSuffix = (hostname: string): boolean =>
  BLOCKED_SUFFIXES.some((suffix) => hostname.endsWith(suffix));
