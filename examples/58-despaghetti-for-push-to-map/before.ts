// Rules 007, 014, 017: for + push -> filter + curried helper + destructured callback (from summarizePostStances).
interface Row {
  id: string;
  stance: string;
  weight: number;
}

interface Voter {
  id: string;
  score: number;
}

export function getSupporters(rows: Row[], factor: number): Voter[] {
  const out: Voter[] = [];
  for (const r of rows) {
    if (r.stance === "support") {
      out.push({ id: r.id, score: r.weight * factor });
    }
  }
  return out;
}
