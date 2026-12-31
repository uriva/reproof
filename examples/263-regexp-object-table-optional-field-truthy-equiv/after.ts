interface RouteRule {
  kind: string;
  pattern: RegExp;
  alt?: RegExp;
}

const ROUTE_RULES: readonly RouteRule[] = [
  { kind: "api", pattern: /^\/api\//i, alt: /^json/i },
  { kind: "static", pattern: /^\/static\//i },
  { kind: "health", pattern: /^\/health$/i, alt: /^probe/i },
];

export function classifyRoute(path: string, header: string): string {
  for (const rule of ROUTE_RULES) {
    if (rule.pattern.test(path) || (rule.alt && rule.alt.test(header))) {
      return rule.kind;
    }
  }
  return "page";
}
