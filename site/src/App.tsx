import { useState } from "react";
import {
  Check,
  ChevronDown,
  Copy,
  GitCompareArrows,
  Github,
  Moon,
  ShieldAlert,
  ShieldCheck,
  Sun,
  X,
} from "lucide-react";

type Theme = "light" | "dark";

const THEME_STORAGE_KEY = "reproof-theme";
const GITHUB_URL = "https://github.com/uriva/reproof";

function getInitialTheme(): Theme {
  if (typeof window === "undefined") return "light";
  try {
    const saved = window.localStorage.getItem(THEME_STORAGE_KEY);
    if (saved === "dark" || saved === "light") return saved;
  } catch {
    // ignore
  }
  if (document.documentElement.classList.contains("dark")) return "dark";
  return window.matchMedia?.("(prefers-color-scheme: dark)").matches ? "dark" : "light";
}

function LogoMark({ className = "w-5 h-5" }: { className?: string }) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} aria-hidden="true">
      <rect width="64" height="64" rx="16" fill="#0A0A0A" className="dark:fill-white" />
      <path
        d="M18 33.5L27.5 43L46 22"
        stroke="#FFFFFF"
        strokeWidth="5"
        strokeLinecap="round"
        strokeLinejoin="round"
        className="dark:stroke-black"
      />
      <path
        d="M18 52.5H46"
        stroke="#FFFFFF"
        strokeWidth="4"
        strokeLinecap="round"
        opacity="0.45"
        className="dark:stroke-black"
      />
    </svg>
  );
}

function CodeBlock({ title, code }: { title: string; code: string }) {
  const [copied, setCopied] = useState(false);
  const copy = async () => {
    try {
      await navigator.clipboard.writeText(code);
      setCopied(true);
      setTimeout(() => setCopied(false), 1600);
    } catch {
      // clipboard unavailable (e.g. permissions) — selection still works
    }
  };
  return (
    <div className="rounded-2xl border border-neutral-800 bg-[#0a0a0a] overflow-hidden">
      <div className="flex items-center justify-between px-4 py-2 border-b border-white/10">
        <span className="font-mono-code text-[11px] text-neutral-400">{title}</span>
        <button
          type="button"
          onClick={copy}
          aria-label={`Copy ${title}`}
          className="inline-flex items-center gap-1 text-neutral-400 hover:text-white text-[11px] font-medium transition-colors cursor-pointer"
        >
          {copied ? <Check className="w-3.5 h-3.5" /> : <Copy className="w-3.5 h-3.5" />}
          <span>{copied ? "Copied" : "Copy"}</span>
        </button>
      </div>
      <pre className="overflow-x-auto p-4 font-mono-code text-[11px] leading-[1.75] text-neutral-200">{code}</pre>
    </div>
  );
}

function Segmented<T extends string>({
  value,
  onChange,
  options,
  ariaLabel,
  columns = 3,
}: {
  value: T;
  onChange: (v: T) => void;
  options: { id: T; label: string; mono?: boolean }[];
  ariaLabel: string;
  columns?: 3 | 4;
}) {
  const gridCols = columns === 4 ? "grid-cols-2 sm:grid-cols-4" : "grid-cols-3";
  return (
    <div
      role="group"
      aria-label={ariaLabel}
      className={`grid ${gridCols} gap-1 p-1 rounded-2xl bg-neutral-100 dark:bg-neutral-900 border border-neutral-200/80 dark:border-neutral-800`}
    >
      {options.map((opt) => {
        const active = value === opt.id;
        return (
          <button
            key={opt.id}
            type="button"
            aria-pressed={active}
            onClick={() => onChange(opt.id)}
            className={`inline-flex items-center justify-center gap-1.5 py-2.5 px-2 rounded-xl text-xs font-medium transition-all cursor-pointer ${
              active
                ? "bg-white dark:bg-[#1a1a1a] text-black dark:text-white shadow-xs"
                : "text-neutral-500 hover:text-neutral-800 dark:text-neutral-400 dark:hover:text-neutral-200"
            } ${opt.mono ? "font-mono-code" : ""}`}
          >
            <span className="truncate">{opt.label}</span>
          </button>
        );
      })}
    </div>
  );
}

// Same matching rule as the CLI (policy.ts): case-insensitive, `*` wildcard.
function authorMatches(patterns: string[], identity: string): boolean {
  const id = identity.trim().toLowerCase();
  const escapeRegExp = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  return patterns.some((pattern) => {
    const body = pattern.trim().toLowerCase().split("*").map(escapeRegExp).join(".*");
    return new RegExp(`^${body}$`).test(id);
  });
}

type ChangeKind = "refactor" | "behaviour" | "unproven";
type AuthorId = "mallory" | "uriva" | "maintainers-alice";
type ExampleId = "lookup" | "trycatch" | "destructure" | "truthiness";

const ALLOWED_PATTERNS = ["uriva", "maintainers-*"];
const AUTHOR_LABELS: Record<AuthorId, string> = {
  mallory: "mallory",
  uriva: "uriva",
  "maintainers-alice": "maintainers-alice",
};

interface RefactorExample {
  id: ExampleId;
  tab: string;
  caption: string;
  before: string;
  after: string;
}

const EXAMPLES: Record<ExampleId, RefactorExample> = {
  lookup: {
    id: "lookup",
    tab: "Lookup table",
    caption:
      "Switch dispatch refactored into a static lookup table with array find, optional chaining, and a fallback string. Both versions agree on every string input.",
    before: [
      "export function statusLabel(code: string): string {",
      "  switch (code) {",
      '    case "ok":',
      '      return "Succeeded";',
      '    case "created":',
      '      return "Resource created";',
      '    case "denied":',
      '      return "Access denied";',
      '    case "missing":',
      '      return "Not found";',
      "    default:",
      '      return "Unknown status";',
      "  }",
      "}",
    ].join("\n"),
    after: [
      "const STATUS_LABELS = [",
      '  { code: "ok", label: "Succeeded" },',
      '  { code: "created", label: "Resource created" },',
      '  { code: "denied", label: "Access denied" },',
      '  { code: "missing", label: "Not found" },',
      "];",
      "",
      "export function statusLabel(code: string): string {",
      "  const hit = STATUS_LABELS.find(",
      "    (row) => row.code === code,",
      "  );",
      '  return hit?.label ?? "Unknown status";',
      "}",
    ].join("\n"),
  },
  trycatch: {
    id: "trycatch",
    tab: "Try / catch",
    caption:
      "Mutable error flags refactored into an extracted throwing helper and direct returns inside synchronous try/catch. Both return values and thrown errors match across every input.",
    before: [
      "export function loadOrFallback(",
      "  raw: number,",
      "  fallback: string,",
      "): string {",
      "  let failed = false;",
      '  let value = "";',
      "  let message = fallback;",
      "  try {",
      "    if (raw <= 0) {",
      '      throw new RangeError("must be positive");',
      "    }",
      '    value = "ok:" + String(raw * 2);',
      "  } catch (err) {",
      "    failed = true;",
      "    if (err instanceof Error) {",
      "      message = err.message;",
      "    }",
      "  }",
      "  if (failed) {",
      '    return "err:" + message;',
      "  }",
      "  return value;",
      "}",
    ].join("\n"),
    after: [
      "function validatePositive(raw: number): number {",
      "  if (raw <= 0) {",
      '    throw new RangeError("must be positive");',
      "  }",
      "  return raw * 2;",
      "}",
      "",
      "export function loadOrFallback(",
      "  raw: number,",
      "  fallback: string,",
      "): string {",
      "  try {",
      '    return "ok:" + String(validatePositive(raw));',
      "  } catch (err) {",
      "    if (err instanceof Error) {",
      '      return "err:" + err.message;',
      "    }",
      '    return "err:" + fallback;',
      "  }",
      "}",
    ].join("\n"),
  },
  destructure: {
    id: "destructure",
    tab: "Destructuring",
    caption:
      "A for-of loop with array destructuring simplified into a single map callback. Preserves element order and output strings for lists of any length.",
    before: [
      "export function formatPairs(",
      "  rows: string[][],",
      "): string[] {",
      "  const out: string[] = [];",
      "  for (const [key, value] of rows) {",
      '    out.push(key + "=" + value);',
      "  }",
      "  return out;",
      "}",
    ].join("\n"),
    after: [
      "export function formatPairs(",
      "  rows: string[][],",
      "): string[] {",
      "  return rows.map(",
      '    ([key, value]) => key + "=" + value,',
      "  );",
      "}",
    ].join("\n"),
  },
  truthiness: {
    id: "truthiness",
    tab: "Truthiness trap",
    caption:
      "Not a pure refactor: JavaScript treats 0 as falsy, so changing if (id) to if (id != null) alters behaviour. Reproof refutes this immediately with formatId(0): before = -1, after = 1.",
    before: [
      "export function formatId(",
      "  id: number | null,",
      "): number {",
      "  if (id) {",
      "    return id + 1;",
      "  }",
      "  return -1;",
      "}",
    ].join("\n"),
    after: [
      "export function formatId(",
      "  id: number | null,",
      "): number {",
      "  if (id != null) {",
      "    return id + 1;",
      "  }",
      "  return -1;",
      "}",
    ].join("\n"),
  },
};

const DIFF_COMMANDS = [
  "# Audit every changed TypeScript function between main and HEAD",
  "npx reproof diff main..HEAD",
  "",
  "# Generate a PR-ready Markdown report, or fail on unverified functions",
  "npx reproof diff main..HEAD --markdown --out assurance-report.md",
  "npx reproof diff --base origin/main --head HEAD --strict",
].join("\n");

const CONFIG_JSON = `{
  "version": 1,
  "checks": [
    {
      "path": "src/pricing.ts",
      "entry": "price",
      "allowedNonRefactorAuthors": [
        "uriva",
        "maintainers-*",
        "release-bot@ci.example"
      ]
    },
    {
      "path": "src/scoring.ts",
      "entry": "score",
      "allowedNonRefactorAuthors": ["uriva"],
      "allowInconclusive": false
    }
  ]
}`;

const YAML_CODE = [
  "name: reproof",
  "on: [pull_request]",
  "",
  "jobs:",
  "  reproof-policy:",
  "    runs-on: ubuntu-latest",
  "    steps:",
  "      - uses: actions/checkout@v5",
  "        with:",
  "          fetch-depth: 0        # the base SHA must exist locally",
  "      - uses: actions/setup-node@v5",
  "        with:",
  "          node-version: 22",
  "      - run: npm ci",
  "      - name: Install Lean (elan, pinned)",
  "        run: |",
  "          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \\",
  "            | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0",
  "      - name: Audit diff & enforce policy",
  "        env:",
  "          BASE_SHA: ${{ github.event.pull_request.base.sha }}",
  "          PR_AUTHOR: ${{ github.event.pull_request.user.login }}",
  "        run: |",
  '          npx reproof diff --base "$BASE_SHA" --head HEAD --markdown',
  '          npx reproof check --base "$BASE_SHA" --author "$PR_AUTHOR"',
].join("\n");

const TERMINAL_LINES: { text: string; tone: "cmd" | "ok" | "bad" | "warn" | "dim" }[] = [
  { text: "$ reproof diff main..HEAD", tone: "cmd" },
  { text: "reproof diff (main..HEAD): 3 changed function(s)", tone: "dim" },
  { text: "✓ [proven] src/status.ts :: statusLabel (modified)", tone: "ok" },
  { text: "    Lean kernel proof (0 custom axioms) + 42 JS fuzz probes clean", tone: "dim" },
  { text: "✗ [semantic-change] src/users.ts :: formatId (modified)", tone: "bad" },
  { text: "    counterexample found", tone: "dim" },
  { text: "    input:  formatId(0)", tone: "dim" },
  { text: "    before: -1", tone: "dim" },
  { text: "    after:  1", tone: "dim" },
  { text: "? [unverified] src/session.ts :: closeSession (modified)", tone: "warn" },
  { text: "    could not verify (2 reasons):", tone: "dim" },
  { text: "      - [syntax] try/finally [both]: finally blocks are not formally modelled", tone: "dim" },
  { text: "      - [side-effect] method call [after]: external I/O cannot be proven pure", tone: "dim" },
  { text: "      (JS differential fuzz: 36 probe(s) clean; not a formal proof)", tone: "dim" },
  { text: "", tone: "dim" },
  { text: "Summary: 1 proven, 1 semantic-change, 1 unverified", tone: "cmd" },
];

const COVERAGE_ITEMS = [
  {
    title: "Lookup tables & optional indexing",
    body: "Static tables, array find, optional element access, optional chaining, and nullish fallbacks.",
  },
  {
    title: "Exact JS optional truthiness",
    body: "Models 0, empty strings, and false distinctly from null and undefined across conditions, negation, and filter(Boolean).",
  },
  {
    title: "Destructuring & sound in checks",
    body: "Array and for-of destructuring, plus in-operator key checks on static lookup tables while rejecting unsafe prototype keys.",
  },
  {
    title: "Synchronous try / catch / throw",
    body: "Proves equivalent error paths and catches swallowed throws or undefined-error edge cases; loudly rejects finally.",
  },
  {
    title: "Loops, records & class refactors",
    body: "Structured for and for-of loops, immutable array transforms, records, and stateless or stateful class-to-function refactors.",
  },
  {
    title: "Adversarial JS boundary fuzzing",
    body: "Checks real JavaScript behaviour on floats, -0, NaN, Infinity, sparse arrays, and thrown sentinels alongside formal proofs.",
  },
];

export function App() {
  const [theme, setTheme] = useState<Theme>(getInitialTheme);
  const [openHow, setOpenHow] = useState(false);
  const [exampleId, setExampleId] = useState<ExampleId>("lookup");
  const [changeKind, setChangeKind] = useState<ChangeKind>("behaviour");
  const [author, setAuthor] = useState<AuthorId>("mallory");
  const [allowInconclusive, setAllowInconclusive] = useState(false);

  const toggleTheme = () => {
    const next: Theme = theme === "dark" ? "light" : "dark";
    setTheme(next);
    try {
      window.localStorage.setItem(THEME_STORAGE_KEY, next);
    } catch {
      // ignore
    }
    document.documentElement.classList.toggle("dark", next === "dark");
    document.documentElement.style.colorScheme = next;
  };

  const themeLabel = theme === "dark" ? "Switch to light mode" : "Switch to dark mode";
  const authorised = authorMatches(ALLOWED_PATTERNS, AUTHOR_LABELS[author]);
  const activeExample = EXAMPLES[exampleId];

  const verdict =
    changeKind === "refactor"
      ? {
          pass: true,
          title: "PASS — proven pure refactor",
          exit: "exit 0",
          reason:
            "Allowed for any author. The Lean 4 kernel proved old and new agree on every input with zero custom axioms — this change cannot have altered behaviour.",
        }
      : changeKind === "behaviour"
        ? authorised
          ? {
              pass: true,
              title: "PASS — behaviour change by a listed author",
              exit: "exit 0",
              reason:
                "This change really alters behaviour (e.g. formatId(0): before = -1, after = 1), but the author is in allowedNonRefactorAuthors, so policy lets it land.",
            }
          : {
              pass: false,
              title: "FAIL — policy violation",
              exit: "exit 2",
              reason:
                "Behaviour change by an author who is not in allowedNonRefactorAuthors [uriva, maintainers-*]. CI goes red; get a listed author to land it, or turn it into a proven refactor.",
            }
        : allowInconclusive
          ? {
              pass: true,
              title: "PASS — unproven, allowed by allowInconclusive",
              exit: "exit 0",
              reason:
                "Reproof could neither prove nor refute this change, and the check opts into allowing unproven changes (rollout mode). Nothing was formally proven — tighten this once the verified subset covers your code.",
            }
          : authorised
            ? {
                pass: true,
                title: "PASS — unproven change by a listed author",
                exit: "exit 0",
                reason:
                  "Not proven means not a verified refactor, so the author gate applies — and this author is listed, so it lands. Listed authors take responsibility for unproven changes.",
              }
            : {
                pass: false,
                title: "FAIL — unproven change, unlisted author",
                exit: "exit 2",
                reason:
                  "No proof, no counterexample: reproof lists the exact reasons it cannot vouch for this change and treats it as a non-refactor. Land it with a listed author, keep it inside the provable subset, or set allowInconclusive: true.",
              };

  return (
    <div className="min-h-screen flex flex-col bg-white text-[#0a0a0a] dark:bg-[#0a0a0a] dark:text-neutral-100">
      <header className="w-full max-w-[820px] mx-auto px-6 pt-8 flex items-center justify-between gap-3">
        <a href="/" className="inline-flex items-center gap-2">
          <LogoMark />
          <span className="text-base font-semibold tracking-tight">reproof</span>
        </a>
        <div className="flex items-center gap-1.5">
          <a
            href="#diff"
            className="hidden sm:inline-flex items-center gap-1.5 px-3 py-1.5 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium transition-colors"
          >
            reproof diff
          </a>
          <a
            href="#examples"
            className="hidden sm:inline-flex items-center gap-1.5 px-3 py-1.5 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium transition-colors"
          >
            Examples
          </a>
          <a
            href="#ci"
            className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-full bg-black text-white hover:bg-neutral-800 dark:bg-white dark:text-[#0a0a0a] dark:hover:bg-neutral-200 text-xs font-medium transition-colors"
          >
            <ShieldCheck className="w-3.5 h-3.5" />
            <span>CI guide</span>
          </a>
          <a
            href={GITHUB_URL}
            target="_blank"
            rel="noopener noreferrer"
            aria-label="Open source on GitHub"
            title="Open source on GitHub"
            className="inline-flex items-center gap-1.5 px-2.5 py-1.5 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium text-neutral-600 hover:text-black dark:text-neutral-300 dark:hover:text-white transition-colors"
          >
            <Github className="w-3.5 h-3.5" />
            <span className="hidden sm:inline">GitHub</span>
          </a>
          <button
            type="button"
            onClick={toggleTheme}
            aria-label={themeLabel}
            title={themeLabel}
            className="inline-flex items-center justify-center p-1.5 rounded-full text-neutral-400 hover:text-black hover:bg-neutral-100 dark:text-neutral-400 dark:hover:text-white dark:hover:bg-neutral-900 transition-colors cursor-pointer"
          >
            {theme === "dark" ? <Sun className="w-3.5 h-3.5" /> : <Moon className="w-3.5 h-3.5" />}
          </button>
        </div>
      </header>

      <main className="w-full max-w-[820px] mx-auto flex-1 px-6 py-10 space-y-12">
        {/* Hero */}
        <section className="space-y-4">
          <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
            Formal verification · TypeScript · Lean 4 · 123 worked examples
          </p>
          <h1 className="text-4xl sm:text-5xl font-semibold tracking-tight leading-[1.08] text-[#0a0a0a] dark:text-white">
            Don't trust the commit message. Re-prove it.
          </h1>
          <p className="text-base text-neutral-500 dark:text-neutral-400 leading-relaxed max-w-2xl">
            A commit that says “pure refactor” should be checkable, not believable. Reproof translates changed
            TypeScript functions to{" "}
            <a
              href="https://lean-lang.org"
              target="_blank"
              rel="noopener noreferrer"
              className="text-neutral-700 dark:text-neutral-200 underline underline-offset-2 hover:text-black dark:hover:text-white transition-colors"
            >
              Lean 4
            </a>{" "}
            and lets the Lean kernel prove old and new agree for{" "}
            <span className="font-mono-code text-[0.9em] text-neutral-700 dark:text-neutral-200">∀</span> inputs with
            zero custom axioms — or finds a concrete JavaScript counterexample when behaviour changed. Audit whole PRs
            with <span className="font-mono-code text-[0.9em] text-neutral-700 dark:text-neutral-200">reproof diff</span>
            , or enforce an authorship gate in CI:{" "}
            <strong className="font-medium text-neutral-700 dark:text-neutral-200">
              anyone may refactor — only listed authors may change behaviour.
            </strong>
          </p>

          <div className="flex flex-wrap items-center gap-2 pt-1">
            <a
              href="#diff"
              className="inline-flex items-center gap-1.5 px-3.5 py-2 rounded-full bg-black text-white hover:bg-neutral-800 dark:bg-white dark:text-[#0a0a0a] dark:hover:bg-neutral-200 text-xs font-medium transition-colors"
            >
              <GitCompareArrows className="w-3.5 h-3.5" />
              <span>Audit a pull request</span>
            </a>
            <a
              href="#ci"
              className="inline-flex items-center gap-1.5 px-3.5 py-2 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium transition-colors"
            >
              <ShieldCheck className="w-3.5 h-3.5" />
              <span>Add the CI policy gate</span>
            </a>
            <a
              href="#policy"
              className="inline-flex items-center gap-1.5 px-3.5 py-2 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium transition-colors"
            >
              Policy simulator
            </a>
          </div>

          <div className="flex flex-wrap items-center gap-x-5 gap-y-1.5 pt-1 font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">
            <span>$ npm install -D github:uriva/reproof</span>
            <span aria-hidden="true" className="hidden sm:inline text-neutral-300 dark:text-neutral-700">
              |
            </span>
            <span>123 CI-verified examples · 0 custom axioms</span>
          </div>

          <div>
            <button
              type="button"
              onClick={() => setOpenHow((v) => !v)}
              aria-expanded={openHow}
              className={`inline-flex items-center gap-1 text-xs font-medium transition-colors cursor-pointer ${
                openHow
                  ? "text-black dark:text-white"
                  : "text-neutral-500 hover:text-black dark:text-neutral-400 dark:hover:text-white"
              }`}
            >
              <span>How it works</span>
              <ChevronDown className={`w-3.5 h-3.5 transition-transform ${openHow ? "rotate-180" : ""}`} />
            </button>
            {openHow && (
              <div className="mt-3 grid grid-cols-1 sm:grid-cols-3 gap-2.5 animate-fade-in">
                {[
                  {
                    step: "01",
                    title: "Translate or report",
                    body: "Both versions are parsed with the TypeScript compiler API and translated to Lean 4. Unsupported constructs are listed verbatim, never silently approximated.",
                  },
                  {
                    step: "02",
                    title: "Prove ∀ inputs",
                    body: "The Lean 4 kernel verifies that before and after agree for all inputs with zero custom axioms, paired with adversarial JavaScript fuzz probes.",
                  },
                  {
                    step: "03",
                    title: "Refute or gate",
                    body: "Disagreements surface concrete failing inputs. Run reproof diff to audit every changed function in a PR, or reproof check to block unauthorized behaviour changes.",
                  },
                ].map((item) => (
                  <div
                    key={item.step}
                    className="rounded-2xl border border-neutral-200 dark:border-neutral-800 bg-neutral-50/70 dark:bg-[#111111] p-3.5 space-y-1"
                  >
                    <div className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">{item.step}</div>
                    <div className="text-xs font-semibold text-neutral-900 dark:text-white">{item.title}</div>
                    <p className="text-[11px] text-neutral-500 dark:text-neutral-400 leading-relaxed">{item.body}</p>
                  </div>
                ))}
              </div>
            )}
          </div>
        </section>

        {/* Terminal demo */}
        <section aria-label="Terminal demo" className="rounded-2xl border border-neutral-800 bg-[#0a0a0a] overflow-hidden">
          <div className="flex items-center justify-between px-4 py-2.5 border-b border-white/10">
            <div className="flex items-center gap-1.5">
              <span className="w-2.5 h-2.5 rounded-full bg-neutral-700" />
              <span className="w-2.5 h-2.5 rounded-full bg-neutral-700" />
              <span className="w-2.5 h-2.5 rounded-full bg-neutral-700" />
              <span className="ml-2 font-mono-code text-[11px] text-neutral-400">reproof diff</span>
            </div>
            <span className="font-mono-code text-[10px] text-neutral-500">exit 2 · semantic change detected</span>
          </div>
          <div className="p-4 font-mono-code text-[11px] leading-[1.75] overflow-x-auto">
            {TERMINAL_LINES.map((line, i) => (
              <div
                key={i}
                className={
                  line.tone === "cmd"
                    ? "text-neutral-100 whitespace-pre"
                    : line.tone === "ok"
                      ? "text-emerald-400 whitespace-pre"
                      : line.tone === "bad"
                        ? "text-rose-400 whitespace-pre"
                        : line.tone === "warn"
                          ? "text-amber-300 whitespace-pre"
                          : "text-neutral-400 whitespace-pre"
                }
              >
                {line.text || "\u00A0"}
              </div>
            ))}
          </div>
        </section>

        {/* Git-diff assurance */}
        <section id="diff" className="scroll-mt-8 space-y-5">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
              Git-diff assurance
            </p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">
              Audit every changed function in one command
            </h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              Point <span className="font-mono-code text-[12px]">reproof diff</span> at any commit range or working
              tree. It extracts every changed TypeScript function and class method, runs formal proofs alongside
              adversarial JavaScript boundary fuzzing, and emits terminal output, Markdown PR summaries, or JSON.
            </p>
          </div>

          <div className="grid grid-cols-1 sm:grid-cols-3 gap-2.5">
            {[
              {
                verdict: "proven",
                exit: "exit 0",
                tone: "text-emerald-700 dark:text-emerald-400",
                title: "Formally equivalent",
                body: "Lean 4 kernel proof with zero custom axioms plus clean adversarial JS fuzzing, or pure TypeScript type-erasure with zero runtime tokens changed.",
              },
              {
                verdict: "semantic-change",
                exit: "exit 2",
                tone: "text-rose-700 dark:text-rose-400",
                title: "Concrete counterexample",
                body: "Disproven with an exact failing input from Lean or adversarial JS fuzzing, a changed signature, or a breaking export change.",
              },
              {
                verdict: "unverified",
                exit: "exit 0 · --strict 3",
                tone: "text-amber-700 dark:text-amber-300",
                title: "Every exact blocker",
                body: "Walks both versions and lists every unsupported construct, side effect, or external dependency — never stopping at the first error.",
              },
            ].map((item) => (
              <div
                key={item.verdict}
                className="rounded-2xl border border-neutral-200 dark:border-neutral-800 bg-neutral-50/70 dark:bg-[#111111] p-4 space-y-1.5"
              >
                <div className="flex items-baseline justify-between gap-2">
                  <span className={`font-mono-code text-[11px] font-medium ${item.tone}`}>{item.verdict}</span>
                  <span className="font-mono-code text-[10px] text-neutral-400 dark:text-neutral-500">
                    {item.exit}
                  </span>
                </div>
                <div className="text-xs font-semibold text-neutral-900 dark:text-white">{item.title}</div>
                <p className="text-[11px] text-neutral-500 dark:text-neutral-400 leading-relaxed">{item.body}</p>
              </div>
            ))}
          </div>

          <CodeBlock title="cli" code={DIFF_COMMANDS} />
        </section>

        {/* Real TypeScript refactors & expanded coverage */}
        <section id="examples" className="scroll-mt-8 space-y-5">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
              123 worked examples
            </p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">
              Real TypeScript refactors, checked before and after
            </h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              Reproof handles everyday refactors beyond toy arithmetic — lookup tables, synchronous error handling,
              destructuring loops, and subtle JavaScript truthiness bugs.
            </p>
          </div>

          <div className="space-y-3">
            <Segmented<ExampleId>
              ariaLabel="TypeScript refactor examples"
              value={exampleId}
              onChange={setExampleId}
              columns={4}
              options={[
                { id: "lookup", label: EXAMPLES.lookup.tab },
                { id: "trycatch", label: EXAMPLES.trycatch.tab },
                { id: "destructure", label: EXAMPLES.destructure.tab },
                { id: "truthiness", label: EXAMPLES.truthiness.tab },
              ]}
            />

            <div
              key={activeExample.id}
              className="grid grid-cols-1 md:grid-cols-2 gap-3 animate-fade-in"
            >
              <div className="rounded-2xl border border-neutral-800 bg-[#0a0a0a] overflow-hidden">
                <div className="px-4 py-2 border-b border-white/10 font-mono-code text-[11px] text-neutral-400">
                  before.ts
                </div>
                <pre className="overflow-x-auto p-4 font-mono-code text-[11px] leading-[1.7] text-neutral-200">
                  {activeExample.before}
                </pre>
              </div>
              <div className="rounded-2xl border border-neutral-800 bg-[#0a0a0a] overflow-hidden">
                <div className="px-4 py-2 border-b border-white/10 font-mono-code text-[11px] text-neutral-400">
                  after.ts
                </div>
                <pre className="overflow-x-auto p-4 font-mono-code text-[11px] leading-[1.7] text-neutral-200">
                  {activeExample.after}
                </pre>
              </div>
            </div>

            <p className="text-xs text-neutral-500 dark:text-neutral-400 leading-relaxed px-1">
              {activeExample.caption}
            </p>
          </div>

          <div className="grid grid-cols-1 sm:grid-cols-2 gap-2.5 pt-1">
            {COVERAGE_ITEMS.map((item) => (
              <div
                key={item.title}
                className="rounded-2xl border border-neutral-200 dark:border-neutral-800 bg-white dark:bg-[#111111] p-4 space-y-1"
              >
                <div className="text-xs font-semibold text-neutral-900 dark:text-white">{item.title}</div>
                <p className="text-[11px] text-neutral-500 dark:text-neutral-400 leading-relaxed">{item.body}</p>
              </div>
            ))}
          </div>
        </section>

        {/* Policy simulator */}
        <section id="policy" className="scroll-mt-8 space-y-3">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
              Interactive
            </p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">Try the policy</h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              The same rules <span className="font-mono-code text-[12px]">reproof check</span> enforces in CI, with{" "}
              <span className="font-mono-code text-[12px]">allowedNonRefactorAuthors = ["uriva", "maintainers-*"]</span>
              . Pick a change and an author:
            </p>
          </div>

          <div className="rounded-2xl border border-neutral-200 dark:border-neutral-800 bg-white dark:bg-[#111111] p-5 space-y-4">
            <div className="space-y-2">
              <div className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">the change</div>
              <Segmented<ChangeKind>
                ariaLabel="Type of change"
                value={changeKind}
                onChange={setChangeKind}
                options={[
                  { id: "refactor", label: "Proven refactor" },
                  { id: "behaviour", label: "Behaviour change" },
                  { id: "unproven", label: "Unproven" },
                ]}
              />
            </div>
            <div className="space-y-2">
              <div className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">the author</div>
              <Segmented<AuthorId>
                ariaLabel="Commit author"
                value={author}
                onChange={setAuthor}
                options={[
                  { id: "mallory", label: "mallory", mono: true },
                  { id: "uriva", label: "uriva", mono: true },
                  { id: "maintainers-alice", label: "maintainers-alice", mono: true },
                ]}
              />
            </div>
            <div className="flex items-center justify-between gap-3">
              <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">
                allowInconclusive: {allowInconclusive ? "true" : "false"}
                {changeKind !== "unproven" ? " · applies to unproven changes" : ""}
              </span>
              <button
                type="button"
                role="switch"
                aria-checked={allowInconclusive}
                aria-label="allowInconclusive"
                onClick={() => setAllowInconclusive((v) => !v)}
                className={`shrink-0 w-9 h-5 rounded-full border transition-colors cursor-pointer ${
                  allowInconclusive
                    ? "bg-black dark:bg-white border-black dark:border-white"
                    : "bg-transparent border-neutral-300 dark:border-neutral-700"
                }`}
              >
                <span
                  className={`block w-3.5 h-3.5 rounded-full transition-transform ${
                    allowInconclusive
                      ? "translate-x-[18px] bg-white dark:bg-[#0a0a0a]"
                      : "translate-x-[3px] bg-neutral-400 dark:bg-neutral-500"
                  }`}
                />
              </button>
            </div>

            <div
              className={`rounded-xl border p-3.5 space-y-1.5 animate-fade-in ${
                verdict.pass
                  ? "border-emerald-200 dark:border-emerald-900/60 bg-emerald-50 dark:bg-emerald-950/30"
                  : "border-rose-200 dark:border-rose-900/60 bg-rose-50 dark:bg-rose-950/30"
              }`}
              key={verdict.title}
            >
              <div className="flex items-center justify-between gap-3">
                <span
                  className={`inline-flex items-center gap-1.5 text-xs font-semibold ${
                    verdict.pass
                      ? "text-emerald-700 dark:text-emerald-300"
                      : "text-rose-700 dark:text-rose-300"
                  }`}
                >
                  {verdict.pass ? <Check className="w-3.5 h-3.5" /> : <X className="w-3.5 h-3.5" />}
                  {verdict.title}
                </span>
                <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">
                  {verdict.exit}
                </span>
              </div>
              <p className="text-xs text-neutral-600 dark:text-neutral-300 leading-relaxed">{verdict.reason}</p>
              <p className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">
                CI job: {verdict.pass ? "green — merge allowed by reproof" : "red — merge blocked by reproof"}
              </p>
            </div>
          </div>
        </section>

        {/* CI guide */}
        <section id="ci" className="scroll-mt-8 space-y-6">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
              CI/CD guide
            </p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">
              Fail the build when policy isn't met
            </h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              Three steps: declare the policy in a config file committed to your repo, wire{" "}
              <span className="font-mono-code text-[12px]">reproof diff</span> and{" "}
              <span className="font-mono-code text-[12px]">reproof check</span> into CI, and let the exit code do the
              enforcing. Install reproof as a dev dependency first —{" "}
              <span className="font-mono-code text-[12px]">npm install -D github:uriva/reproof</span> — and commit the
              lockfile.
            </p>
          </div>

          <div className="space-y-3">
            <div className="flex items-baseline gap-2.5">
              <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">01</span>
              <h3 className="text-sm font-semibold text-neutral-900 dark:text-white">Declare the policy</h3>
            </div>
            <p className="text-xs text-neutral-500 dark:text-neutral-400 leading-relaxed pl-7">
              Each check watches one file and one entry function. Proven refactors pass for everyone; anything else —
              a behaviour change, or a change reproof cannot prove — passes only for{" "}
              <span className="font-mono-code text-[11px]">allowedNonRefactorAuthors</span>. Patterns are
              case-insensitive and support <span className="font-mono-code text-[11px]">*</span> wildcards; they match
              the PR author's login and email.
            </p>
            <CodeBlock title="reproof.config.json" code={CONFIG_JSON} />
          </div>

          <div className="space-y-3">
            <div className="flex items-baseline gap-2.5">
              <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">02</span>
              <h3 className="text-sm font-semibold text-neutral-900 dark:text-white">Wire it into CI</h3>
            </div>
            <p className="text-xs text-neutral-500 dark:text-neutral-400 leading-relaxed pl-7">
              <span className="font-mono-code text-[11px]">reproof diff</span> summarizes every changed function in the
              PR, and <span className="font-mono-code text-[11px]">reproof check</span> reads each “before” version
              from git at the PR's base SHA to enforce authorship rules. Push-to-main variant: use{" "}
              <span className="font-mono-code text-[11px]">{"${{ github.event.before }}"}</span> as the base and the
              head commit's author as <span className="font-mono-code text-[11px]">--author</span>.
            </p>
            <CodeBlock title=".github/workflows/reproof.yml" code={YAML_CODE} />
          </div>

          <div className="space-y-3">
            <div className="flex items-baseline gap-2.5">
              <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">03</span>
              <h3 className="text-sm font-semibold text-neutral-900 dark:text-white">The verdicts</h3>
            </div>
            <div className="rounded-2xl border border-neutral-200 dark:border-neutral-800 bg-white dark:bg-[#111111] overflow-hidden">
              {[
                {
                  what: "Proven pure refactor",
                  verdict: "PASS · exit 0",
                  detail: "Any author. The Lean 4 kernel proved old = new for all inputs with zero custom axioms.",
                },
                {
                  what: "Behaviour changed — counterexample, signature change, new or deleted file",
                  verdict: "listed authors only",
                  detail: "Otherwise a policy violation · exit 2. The job fails and the merge is blocked.",
                },
                {
                  what: "Unproven — inconclusive, or outside the provable subset",
                  verdict: "listed authors only*",
                  detail:
                    "*Everyone, only if the check sets allowInconclusive: true. That's rollout mode; nothing is formally proven.",
                },
                {
                  what: "Watched file unchanged",
                  verdict: "skipped · PASS",
                  detail: "No prover run at all — unchanged files cost nothing.",
                },
              ].map((row, i, rows) => (
                <div
                  key={row.what}
                  className={`px-4 py-3 space-y-1 ${i < rows.length - 1 ? "border-b border-neutral-200 dark:border-neutral-800" : ""}`}
                >
                  <div className="flex items-baseline justify-between gap-3">
                    <span className="text-xs font-semibold text-neutral-900 dark:text-white">{row.what}</span>
                    <span className="font-mono-code text-[11px] shrink-0 text-neutral-400 dark:text-neutral-500">
                      {row.verdict}
                    </span>
                  </div>
                  <p className="text-[11px] text-neutral-500 dark:text-neutral-400 leading-relaxed">{row.detail}</p>
                </div>
              ))}
            </div>
          </div>

          <div className="rounded-xl border border-rose-200 dark:border-rose-900/60 bg-rose-50 dark:bg-rose-950/30 p-3.5 flex gap-2.5">
            <ShieldAlert className="w-4 h-4 shrink-0 mt-px text-rose-700 dark:text-rose-300" />
            <p className="text-xs text-rose-700 dark:text-rose-300 leading-relaxed">
              <span className="font-semibold">Protect the policy file itself.</span>{" "}
              <span className="font-mono-code text-[11px]">reproof.config.json</span> is the root of trust — anyone who
              can edit it can allow themselves. Put it under CODEOWNERS review (e.g.{" "}
              <span className="font-mono-code text-[11px]">reproof.config.json @your-org/maintainers</span>). And
              remember reproof is a gate, not an approval: pair it with human review for behaviour changes.
            </p>
          </div>
        </section>

        {/* Honest proof boundaries */}
        <section id="scope" className="scroll-mt-8 space-y-4">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
              Honest scope
            </p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">
              What Lean proves — and what stays outside
            </h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              Proving equivalence of <em>all</em> of JavaScript would mean formalising all of ECMAScript. Reproof
              instead draws a hard line between machine-checked Lean 4 proofs, adversarial JavaScript testing, and
              unsupported constructs — and tells you exactly which layer backs every verdict.
            </p>
          </div>
          <div className="grid grid-cols-1 sm:grid-cols-3 gap-2.5">
            {[
              {
                step: "formal proof · lean 4",
                title: "∀ inputs, 0 custom axioms",
                body: "Inside the supported subset — pure functions, structured loops, records, lookup tables, exact optional truthiness, destructuring, and synchronous try/catch/throw — the Lean 4 kernel checks equivalence for all inputs. Numbers are modelled as mathematical integers.",
              },
              {
                step: "js fuzzing · not a proof",
                title: "Adversarial runtime checks",
                body: "Real JavaScript execution probes floats, -0, NaN, Infinity, sparse arrays, thrown undefined sentinels, and async rejections. Passing fuzz probes finds bugs fast, but is reported separately and never counted as a formal proof.",
              },
              {
                step: "unverified · explicit",
                title: "Every blocker listed",
                body: "try/finally, prototype-chain key checks on plain objects, floating-point math, external I/O, and unresolved cross-file dependencies are never guessed. reproof diff itemizes every exact reason across both versions.",
              },
            ].map((item) => (
              <div
                key={item.step}
                className="rounded-2xl border border-neutral-200 dark:border-neutral-800 bg-neutral-50/70 dark:bg-[#111111] p-4 space-y-1.5"
              >
                <div className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">{item.step}</div>
                <div className="text-xs font-semibold text-neutral-900 dark:text-white">{item.title}</div>
                <p className="text-[11px] text-neutral-500 dark:text-neutral-400 leading-relaxed">{item.body}</p>
              </div>
            ))}
          </div>
          <p className="text-xs text-neutral-400 dark:text-neutral-500 leading-relaxed">
            123 worked examples — variable renames, helper extraction, lookup tables, optional truthiness checks, array
            and for-of destructuring, key-membership checks, synchronous try/catch/throw, structured loops, class
            refactors, and deliberate counterexamples and loud rejections — live in the{" "}
            <a
              href={`${GITHUB_URL}/tree/main/examples`}
              target="_blank"
              rel="noopener noreferrer"
              className="text-neutral-600 dark:text-neutral-300 underline underline-offset-2 hover:text-black dark:hover:text-white transition-colors"
            >
              repo's examples/
            </a>{" "}
            directory, each asserted by CI.
          </p>
        </section>
      </main>

      <footer className="w-full max-w-[820px] mx-auto px-6 py-8 border-t border-neutral-200 dark:border-neutral-800 flex flex-wrap items-center justify-between gap-3">
        <span className="inline-flex items-center gap-2 text-xs text-neutral-400 dark:text-neutral-500">
          <LogoMark className="w-4 h-4 opacity-70" />
          reproof · MIT · Lean v4.36.0
        </span>
        <span className="flex items-center gap-4 text-xs text-neutral-400 dark:text-neutral-500">
          <a
            href={GITHUB_URL}
            target="_blank"
            rel="noopener noreferrer"
            className="hover:text-black dark:hover:text-white transition-colors"
          >
            GitHub
          </a>
          <a
            href="https://noauth.uriv.me"
            target="_blank"
            rel="noopener noreferrer"
            className="hover:text-black dark:hover:text-white transition-colors"
          >
            noauth.uriv.me
          </a>
          <a
            href="https://uriv.me"
            target="_blank"
            rel="noopener noreferrer"
            className="hover:text-black dark:hover:text-white transition-colors"
          >
            uriv.me
          </a>
        </span>
      </footer>
    </div>
  );
}
