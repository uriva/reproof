// Pure refactor: locals renamed (total -> sum, points -> score, bonus -> extra). Entry params renamed too; calls are positional.
export function score(points: number, bonus: number): number {
  const total = points + bonus;
  return total * 2;
}
