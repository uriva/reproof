// Rules 004, 012, 017: objective evaluation (from majesty-game evaluateObjective).
interface Lair {
  hp: number;
  kind: string;
}

interface Progress {
  current: number;
  target: number;
  done: boolean;
}

export function evalDestroyLairs(
  initialLairs: Lair[],
  liveLairs: Lair[],
  lairType: string,
  count: number,
  totalDestroyed: number,
  baselineDestroyed: number,
): Progress {
  const target = count > 0 ? count : 1;
  if (lairType !== "") {
    const initial = initialLairs.filter((l) => l.kind === lairType).length;
    const live = liveLairs.filter((l) => l.hp > 0 && l.kind === lairType).length;
    const current = Math.min(Math.max(0, initial - live), target);
    return { current, target, done: current >= target };
  }
  const current = Math.min(Math.max(0, totalDestroyed - baselineDestroyed), target);
  return { current, target, done: current >= target };
}
