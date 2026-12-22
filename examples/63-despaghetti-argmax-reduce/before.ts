// Rule 007 (argmax): imperative best-by-score loop -> filter + reduce (from buildWordDiffRows findBestMatch).
interface Candidate {
  idx: number;
  score: number;
}

export function findBest(candidates: Candidate[], threshold: number): Candidate | null {
  let best: Candidate | null = null;
  for (const c of candidates) {
    if (c.score >= threshold) {
      if (best === null) {
        best = c;
      } else if (c.score > best.score) {
        best = c;
      }
    }
  }
  return best;
}
