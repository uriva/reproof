// Array.findIndex + slice + Option-returning find + optional chaining.
// Before: chained find()?.id ?? null.
interface Task {
  id: string;
  pending: boolean;
}

export function nextPendingId(tasks: Task[], afterId: string): string | null {
  const currentIndex = tasks.findIndex((task) => task.id === afterId);
  if (currentIndex < 0) return null;
  return tasks.slice(currentIndex + 1).find((task) => task.pending)?.id ?? null;
}
