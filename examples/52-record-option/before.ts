// Records, destructuring, nullable narrowing, and object spread update.
interface User {
  name: string;
  score: number;
  bonus: number | null;
}

export function applyBonus(u: User): User {
  const { name, score, bonus } = u;
  if (bonus !== null) {
    return { name, score: score + bonus, bonus: null };
  }
  return { name, score, bonus: null };
}
