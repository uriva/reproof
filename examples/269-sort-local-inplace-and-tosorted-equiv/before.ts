// Local in-place sort on a fresh slice copy using a ternary 3-way comparator.
interface Task {
  id: number;
  priority: number;
}

export function sortTasks(tasks: readonly Task[]): Task[] {
  const copy = tasks.slice();
  copy.sort((a, b) => (a.priority < b.priority ? -1 : a.priority > b.priority ? 1 : 0));
  return copy;
}
