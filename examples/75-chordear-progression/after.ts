interface Step {
  id: string;
}

export const partitionProgression = (
  steps: Step[],
  isLearned: (id: string) => boolean,
): [Step[], Step[], Step[]] => {
  const learned = steps.filter(({ id }) => isLearned(id));
  const unlearned = steps.filter(({ id }) => !isLearned(id));
  return [learned, unlearned.slice(0, 1), unlearned.slice(1)];
};
