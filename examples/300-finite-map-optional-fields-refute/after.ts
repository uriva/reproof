const REGION_CATALOG = Object.freeze({
  "north-a": { code: "na", tag: "primary" },
  "south-b": { code: "sb" },
} as const);

type RegionId = keyof typeof REGION_CATALOG;

export function regionTag(id: RegionId): string {
  return REGION_CATALOG[id].tag ?? "fallback";
}
