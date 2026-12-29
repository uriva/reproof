type LookupResult = {
  label: string;
  optTag: string;
  extraSize: number;
};

export function lookupCode(k: string, extra: ReadonlySet<string>): LookupResult {
  const optTag = k === "empty" ? "undef" : k === "full" ? "ok" : "absent";
  const extraSize = extra.has(k) ? extra.size : 0;
  const label =
    k === "a" ? "hit:9:2:2:one" : k === "b" ? "hit:2:2:2:one" : "miss:2:2:one";
  return { label, optTag, extraSize };
}
