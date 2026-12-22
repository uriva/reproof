// Rules 004, 008: repeated endsWith chain -> hoisted array + .some() (from assertSafeWebhookUrl).
export function isBlockedSuffix(hostname: string): boolean {
  return (
    hostname.endsWith(".localhost") ||
    hostname.endsWith(".local") ||
    hostname.endsWith(".internal") ||
    hostname.endsWith(".home.arpa")
  );
}
