interface Row {
  id: string;
  stance: string;
  weight: number;
}

interface Voter {
  id: string;
  score: number;
}

const toVoter = (factor: number) => ({ id, weight }: Row): Voter => ({
  id,
  score: weight * factor,
});

export const getSupporters = (rows: Row[], factor: number): Voter[] =>
  rows.filter(({ stance }) => stance === "support").map(toVoter(factor));
