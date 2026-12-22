// Hermetic proof for chord-ear chords.ts: getProgressionState partitioning & evaluateAdvancement.
interface Step {
  id: string;
}

export function partitionProgression(
  steps: Step[],
  isLearned: (id: string) => boolean,
): [Step[], Step[], Step[]] {
  const learned: Step[] = [];
  const learning: Step[] = [];
  const queued: Step[] = [];
  for (const step of steps) {
    if (isLearned(step.id)) {
      learned.push(step);
    } else if (learning.length < 1) {
      learning.push(step);
    } else {
      queued.push(step);
    }
  }
  return [learned, learning, queued];
}
