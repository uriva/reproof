export function classifyRoute(path: string, header: string): string {
  if (/^\/api\//i.test(path) || /^json/i.test(header)) return "api";
  if (/^\/static\//i.test(path)) return "static";
  if (/^\/health$/i.test(path) || /^probe/i.test(header)) return "health";
  return "page";
}
