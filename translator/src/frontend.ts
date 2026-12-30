// Language abstraction seam for reproof.
//
// `proof.ts`, `types.ts`, `prove.ts`, `diff.ts`, and `cli.ts` operate on
// language-neutral `TranslatedUnit` and `ChangedCallablePair` structures;
// each supported programming language registers a `LanguageFrontend` adapter.

export type SourceLanguage = "typescript" | "python";

const TS_EXT_RE = /\.(?:ts|tsx|mts|cts)$/i;
const PY_EXT_RE = /\.py$/i;

export function detectLanguage(filePath: string): SourceLanguage | null {
  if (PY_EXT_RE.test(filePath)) return "python";
  if (TS_EXT_RE.test(filePath) && !filePath.toLowerCase().endsWith(".d.ts")) return "typescript";
  return null;
}

export function isPythonPath(filePath: string): boolean {
  return PY_EXT_RE.test(filePath);
}

export function isTypeScriptPath(filePath: string): boolean {
  return TS_EXT_RE.test(filePath) && !filePath.toLowerCase().endsWith(".d.ts");
}

export function isSupportedSourcePath(filePath: string): boolean {
  return detectLanguage(filePath) !== null;
}
