interface Candidate {
  idx: number;
  score: number;
}

export const findBest = (candidates: Candidate[], threshold: number): Candidate | null =>
  candidates
    .filter(({ score }) => score >= threshold)
    .reduce<Candidate | null>(
      (best: Candidate | null, c: Candidate): Candidate | null =>
        best === null ? c : c.score > best.score ? c : best,
      null,
    );
