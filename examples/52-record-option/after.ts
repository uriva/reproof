interface User {
  name: string;
  score: number;
  bonus: number | null;
}

export function applyBonus(u: User): User {
  return { ...u, score: u.score + (u.bonus ?? 0), bonus: null };
}
