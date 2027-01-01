export const REGION_CATALOG = Object.freeze({
  "north-a": {
    label: "North A",
    code: "na",
    tag: "primary",
    aliases: ["na", "north"],
  },
  "south-b": {
    label: "South B",
    code: "sb",
    aliases: ["sb"],
  },
  "west-c": {
    label: "West C",
    code: "wc",
    tag: "secondary",
    aliases: ["wc", "w"],
  },
} as const);

export type RegionId = keyof typeof REGION_CATALOG;
export const SUPPORTED_REGIONS: readonly RegionId[] = Object.freeze(
  Object.keys(REGION_CATALOG) as RegionId[],
);

export function describeRegion(id: RegionId): string {
  const entry = REGION_CATALOG[id];
  const suffix = entry.tag !== undefined ? entry.tag : "default";
  return `${entry.code}:${suffix}:${SUPPORTED_REGIONS.length}`;
}
