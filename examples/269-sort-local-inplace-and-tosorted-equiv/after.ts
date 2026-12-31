// Refactor: switch to pure non-mutating .toSorted() with subtraction comparator.
interface Task {
  id: number;
  priority: number;
}

export function sortTasks(tasks: readonly Task[]): Task[] {
  return tasks.toSorted((a, b) => a.priority - b.priority);
}
