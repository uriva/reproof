interface Lair {
  hp: number;
  kind: string;
}

interface Progress {
  current: number;
  target: number;
  done: boolean;
}

const toProgress = (raw: number, target: number): Progress => {
  const current = Math.min(Math.max(0, raw), target);
  return { current, target, done: current >= target };
};

const countTypedLairsDestroyed = (
  initialLairs: Lair[],
  liveLairs: Lair[],
  lairType: string,
): number =>
  initialLairs.filter(({ kind }) => kind === lairType).length -
  liveLairs.filter(({ hp, kind }) => hp > 0 && kind === lairType).length;

export const evalDestroyLairs = (
  initialLairs: Lair[],
  liveLairs: Lair[],
  lairType: string,
  count: number,
  totalDestroyed: number,
  baselineDestroyed: number,
): Progress =>
  toProgress(
    lairType !== ""
      ? countTypedLairsDestroyed(initialLairs, liveLairs, lairType)
      : totalDestroyed - baselineDestroyed,
    count > 0 ? count : 1,
  );
