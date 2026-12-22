// Hermetic proof for talktime clustering.ts: anchor partitioning + best-cluster argmax.
interface Obs {
  id: number;
  duration: number;
}

export function partitionAnchors(
  observations: Obs[],
  minDur: number,
  isMustLink: (id: number) => boolean,
): [number[], number[]] {
  let anchors: number[] = [];
  let shorts: number[] = [];
  for (const obs of observations) {
    if (obs.duration >= minDur || isMustLink(obs.id)) {
      anchors.push(obs.id);
    } else {
      shorts.push(obs.id);
    }
  }
  if (anchors.length === 0) {
    anchors = observations.map((o) => o.id);
    shorts = [];
  }
  return [anchors, shorts];
}
