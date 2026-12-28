// Verifies exact JS truthiness & sound narrowing across Option primitives, records, arrays, `!`, `Boolean()`, and `.filter(Boolean)`.
export interface Item {
  score: number;
}

export function classifyOptions(
  id: number | null,
  label: string | null,
  flag: boolean | null,
  item: Item | null,
  tags: string[] | null,
  nums: (number | null)[],
): {
  idScore: number;
  labelText: string;
  flagState: boolean;
  itemScore: number;
  tagCount: number;
  truthyNums: (number | null)[];
} {
  let idScore = 0;
  if (id) {
    idScore = id + 10;
  } else {
    idScore = id === null ? -1 : -2;
  }

  let labelText = "missing";
  if (!label) {
    labelText = label === null ? "null" : "blank";
  } else {
    labelText = label;
  }

  const flagState = Boolean(flag) && !!flag;
  const itemScore = item ? item.score : 0;
  const tagCount = tags ? tags.length : -1;
  const truthyNums = nums.filter(Boolean);

  return { idScore, labelText, flagState, itemScore, tagCount, truthyNums };
}
