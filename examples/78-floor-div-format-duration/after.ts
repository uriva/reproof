// Floor division + modulo radix decomposition + String().padStart().
// After: factors out totalMinutes = floor(total / 60) and derives hours/minutes from it.
const pad2 = (value: number): string => String(value).padStart(2, "0");

export function formatDuration(seconds: number): string {
  const total = Math.max(0, seconds);
  const totalMinutes = Math.floor(total / 60);
  const hours = Math.floor(totalMinutes / 60);
  const minutes = totalMinutes % 60;
  const remainingSeconds = total % 60;
  return `${pad2(hours)}:${pad2(minutes)}:${pad2(remainingSeconds)}`;
}
