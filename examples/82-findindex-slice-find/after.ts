// Array.findIndex + slice + Option-returning find + optional chaining.
// After: explicit undefined check on found element.
interface Task {
  id: string;
  pending: boolean;
}

export function nextPendingId(tasks: Task[], afterId: string): string | null {
  const currentIndex = tasks.findIndex((task) => task.id === afterId);
  if (currentIndex < 0) return null;
  const next: Task | undefined = tasks.slice(currentIndex + 1).find((task) => task.pending);
  return next !== undefined ? next.id : null;
}
