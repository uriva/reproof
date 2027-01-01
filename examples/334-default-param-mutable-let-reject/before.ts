let fallbackValue = 1;
fallbackValue = 2;

export function withFallback(x = fallbackValue): number {
  return x + 1;
}
