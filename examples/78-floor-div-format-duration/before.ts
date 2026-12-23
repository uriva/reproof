// Floor division + modulo radix decomposition + String().padStart().
// Before: computes hours = floor(total / 3600) and minutes = floor((total % 3600) / 60).
function pad(value: number): string {
  return String(value).padStart(2, "0");
}

export function formatDuration(seconds: number): string {
  const total = Math.max(0, seconds);
  const hours = Math.floor(total / 3600);
  const minutes = Math.floor((total % 3600) / 60);
  const remainingSeconds = total % 60;
  return `${pad(hours)}:${pad(minutes)}:${pad(remainingSeconds)}`;
}
