const ENTRIES: readonly [string, number][] = [
  ["a", 1],
  ["b", 2],
  ["a", 9],
];
const TABLE = new Map<string, number>(ENTRIES);
const OPT_TABLE = new Map<string, string | undefined>([
  ["empty", undefined],
  ["full", "ok"],
]);
const TAGS = new Set<string>(["x", "y", "x"]);

type LookupResult = {
  label: string;
  optTag: string;
  extraSize: number;
};

export function lookupCode(k: string, extra: ReadonlySet<string>): LookupResult {
  const numMap = new Map<number, string>([
    [1, "one"],
    [2, "two"],
  ]);
  const nLabel = numMap.get(1) ?? "none";
  const optTag = OPT_TABLE.has(k) ? (OPT_TABLE.get(k) ?? "undef") : "absent";
  const extraSize = extra.has(k) ? extra.size : 0;
  const label = !TABLE.has(k)
    ? `miss:${TABLE.size}:${TAGS.size}:${nLabel}`
    : `hit:${TABLE.get(k) ?? 0}:${TABLE.size}:${TAGS.size}:${nLabel}`;
  return { label, optTag, extraSize };
}
