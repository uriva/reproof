interface Obs {
  id: number;
  duration: number;
}

export const partitionAnchors = (
  observations: Obs[],
  minDur: number,
  isMustLink: (id: number) => boolean,
): [number[], number[]] => {
  const isAnchor = ({ id, duration }: Obs): boolean => duration >= minDur || isMustLink(id);
  const rawAnchors = observations.filter(isAnchor).map(({ id }) => id);
  return rawAnchors.length > 0
    ? [rawAnchors, observations.filter((o) => !isAnchor(o)).map(({ id }) => id)]
    : [observations.map(({ id }) => id), []];
};
