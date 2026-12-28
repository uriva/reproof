export interface Item {
  score: number;
}

export const classifyOptions = (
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
} => {
  const idScore =
    id === null ? -1 : id === 0 ? -2 : id + 10;
  const labelText =
    label === null ? "null" : label === "" ? "blank" : label;
  const flagState = flag === true;
  const itemScore = item !== null ? item.score : 0;
  const tagCount = tags !== null ? tags.length : -1;
  const truthyNums = nums.filter((x) => x !== null && x !== 0);

  return { idScore, labelText, flagState, itemScore, tagCount, truthyNums };
};
