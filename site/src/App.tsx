import { useState } from "react";
import {
  Check,
  ChevronDown,
  Copy,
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
        <span className="font-mono-code text-[11px] text-neutral-500">{title}</span>
        <button
          type="button"
          onClick={copy}
          aria-label={`Copy ${title}`}
          className="inline-flex items-center gap-1 text-neutral-500 hover:text-white text-[11px] font-medium transition-colors cursor-pointer"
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
}: {
  value: T;
  onChange: (v: T) => void;
  options: { id: T; label: string; mono?: boolean }[];
  ariaLabel: string;
}) {
  return (
    <div
      role="group"
      aria-label={ariaLabel}
      className="grid grid-cols-3 gap-1 p-1 rounded-2xl bg-neutral-100 dark:bg-neutral-900 border border-neutral-200/80 dark:border-neutral-800"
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

const ALLOWED_PATTERNS = ["uriva", "maintainers-*"];
const AUTHOR_LABELS: Record<AuthorId, string> = {
  mallory: "mallory",
  uriva: "uriva",
  "maintainers-alice": "maintainers-alice",
};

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
  "      - name: Enforce the reproof policy",
  "        env:",
  "          BASE_SHA: ${{ github.event.pull_request.base.sha }}",
  "          PR_AUTHOR: ${{ github.event.pull_request.user.login }}",
  '        run: npx reproof check --base "$BASE_SHA" --author "$PR_AUTHOR"',
].join("\n");

const TERMINAL_LINES: { text: string; tone: "cmd" | "ok" | "bad" | "dim" }[] = [
  { text: "$ reproof before.ts after.ts --entry combine", tone: "cmd" },
  { text: "✓ PROVEN pure refactor: ∀ (x y : Int), old_combine x y = new_combine x y", tone: "ok" },
  { text: "  proof: by intro x y; simp only [old_combine, new_combine]; grind", tone: "dim" },
  { text: "", tone: "dim" },
  { text: "$ reproof before.ts after.ts --entry bump", tone: "cmd" },
  { text: "✗ NOT a pure refactor — counterexample: bump(0): before = 1, after = 2", tone: "bad" },
];

export function App() {
  const [theme, setTheme] = useState<Theme>(getInitialTheme);
  const [openHow, setOpenHow] = useState(false);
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

  const verdict =
    changeKind === "refactor"
      ? {
          pass: true,
          title: "PASS — proven pure refactor",
          exit: "exit 0",
          reason:
            "Allowed for any author. The Lean kernel checked that old and new agree on every input — this change cannot have altered behaviour.",
        }
      : changeKind === "behaviour"
        ? authorised
          ? {
              pass: true,
              title: "PASS — behaviour change by a listed author",
              exit: "exit 0",
              reason:
                "This change really alters behaviour (e.g. price(0): before = 5, after = 6), but the author is in allowedNonRefactorAuthors, so policy lets it land.",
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
                "Reproof could neither prove nor refute this change, and the check opts into allowing unproven changes (rollout mode). Nothing was proven — tighten this once the subset covers your code.",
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
                  "No proof, no counterexample: reproof can't vouch for this change, so it's treated as a non-refactor. Either land it with a listed author, shrink it into the provable subset, or set allowInconclusive: true.",
              };

  return (
    <div className="min-h-screen flex flex-col bg-white text-[#0a0a0a] dark:bg-[#0a0a0a] dark:text-neutral-100">
      <header className="w-full max-w-2xl mx-auto px-6 pt-8 flex items-center justify-between gap-3">
        <a href="/" className="inline-flex items-center gap-2">
          <LogoMark />
          <span className="text-base font-semibold tracking-tight">reproof</span>
        </a>
        <div className="flex items-center gap-1.5">
          <a
            href="#ci"
            className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-full bg-black text-white hover:bg-neutral-800 dark:bg-white dark:text-[#0a0a0a] dark:hover:bg-neutral-200 text-xs font-medium transition-colors"
          >
            <ShieldCheck className="w-3.5 h-3.5" />
            <span>CI guide</span>
          </a>
          <a
            href="#policy"
            className="hidden sm:inline-flex items-center gap-1.5 px-3 py-1.5 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium transition-colors"
          >
            Policy simulator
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

      <main className="w-full max-w-2xl mx-auto flex-1 px-6 py-10 space-y-10">
        {/* Hero */}
        <section className="space-y-4">
          <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">
            Formal verification · TypeScript · Lean · Open source
          </p>
          <h1 className="text-4xl sm:text-5xl font-semibold tracking-tight leading-[1.08] text-[#0a0a0a] dark:text-white">
            Don't trust the commit message. Re-prove it.
          </h1>
          <p className="text-base text-neutral-500 dark:text-neutral-400 leading-relaxed max-w-lg">
            A commit that says “pure refactor” should be checkable, not believable. Reproof translates a pure
            TypeScript subset to{" "}
            <a
              href="https://lean-lang.org"
              target="_blank"
              rel="noopener noreferrer"
              className="text-neutral-700 dark:text-neutral-200 underline underline-offset-2 hover:text-black dark:hover:text-white transition-colors"
            >
              Lean
            </a>{" "}
            and lets the Lean kernel verify that old and new compute the same thing for{" "}
            <span className="font-mono-code text-[0.9em] text-neutral-700 dark:text-neutral-200">∀</span> inputs.
            In CI it becomes a policy:{" "}
            <strong className="font-medium text-neutral-700 dark:text-neutral-200">anyone may refactor — only listed authors may change behaviour.</strong>
          </p>

          <div className="flex flex-wrap items-center gap-2 pt-1">
            <a
              href="#ci"
              className="inline-flex items-center gap-1.5 px-3.5 py-2 rounded-full bg-black text-white hover:bg-neutral-800 dark:bg-white dark:text-[#0a0a0a] dark:hover:bg-neutral-200 text-xs font-medium transition-colors"
            >
              <ShieldCheck className="w-3.5 h-3.5" />
              <span>Add the CI policy gate</span>
            </a>
            <a
              href="#policy"
              className="inline-flex items-center gap-1.5 px-3.5 py-2 rounded-full border border-neutral-200 dark:border-neutral-800 hover:border-black dark:hover:border-white text-xs font-medium transition-colors"
            >
              Try the policy simulator
            </a>
          </div>
          <p className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">
            $ npm install -D github:uriva/reproof
          </p>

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
                    title: "Translate",
                    body: "Both files are translated construction-by-construction to Lean definitions (old_ / new_). Anything outside the subset is rejected, never mistranslated.",
                  },
                  {
                    step: "02",
                    title: "Prove ∀ inputs",
                    body: "A short tactic search (rfl, simp, grind, omega…) tries to prove old = new for all arguments. The kernel checks whatever tactic found it.",
                  },
                  {
                    step: "03",
                    title: "Refute or gate",
                    body: "No proof? Reproof hunts for a counterexample input. In CI, the verdict feeds your authorship policy — unlisted authors can't land non-refactors.",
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
          <div className="flex items-center gap-1.5 px-4 py-2.5 border-b border-white/10">
            <span className="w-2.5 h-2.5 rounded-full bg-neutral-700" />
            <span className="w-2.5 h-2.5 rounded-full bg-neutral-700" />
            <span className="w-2.5 h-2.5 rounded-full bg-neutral-700" />
            <span className="ml-2 font-mono-code text-[11px] text-neutral-500">terminal</span>
          </div>
          <div className="p-4 font-mono-code text-[11px] leading-[1.8] overflow-x-auto">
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
                        : "text-neutral-500 whitespace-pre"
                }
              >
                {line.text || " "}
              </div>
            ))}
          </div>
        </section>

        {/* Policy simulator */}
        <section id="policy" className="scroll-mt-8 space-y-3">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">Interactive</p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">Try the policy</h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              The same rules <span className="font-mono-code text-[12px]">reproof check</span> enforces in CI, with{" "}
              <span className="font-mono-code text-[12px]">allowedNonRefactorAuthors = ["uriva", "maintainers-*"]</span>.
              Pick a change and an author:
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
                <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">{verdict.exit}</span>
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
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">CI/CD guide</p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">Fail the build when policy isn't met</h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              Three steps: declare the policy in a config file committed to your repo, wire one command into CI, and
              let the exit code do the enforcing. Install reproof as a dev dependency first —{" "}
              <span className="font-mono-code text-[12px]">npm install -D github:uriva/reproof</span> — and commit the lockfile.
            </p>
          </div>

          <div className="space-y-3">
            <div className="flex items-baseline gap-2.5">
              <span className="font-mono-code text-[11px] text-neutral-400 dark:text-neutral-500">01</span>
              <h3 className="text-sm font-semibold text-neutral-900 dark:text-white">Declare the policy</h3>
            </div>
            <p className="text-xs text-neutral-500 dark:text-neutral-400 leading-relaxed pl-7">
              Each check watches one file and one entry function. Proven refactors pass for everyone; anything else —
              a behaviour change, but also a change reproof cannot prove — passes only for{" "}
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
              <span className="font-mono-code text-[11px]">reproof check</span> reads each “before” version from git at
              the PR's base SHA and compares it with your working tree. Push-to-main variant: use{" "}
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
                  detail: "Any author. The Lean kernel checked old = new for all inputs.",
                },
                {
                  what: "Behaviour changed — counterexample, signature change, new or deleted file",
                  verdict: "listed authors only",
                  detail: "Otherwise a policy violation · exit 2. The job fails and the merge is blocked.",
                },
                {
                  what: "Unproven — inconclusive, or outside the provable subset",
                  verdict: "listed authors only*",
                  detail: "*Everyone, only if the check sets allowInconclusive: true. That's rollout mode.",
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

        {/* Semantics / limits */}
        <section className="space-y-4">
          <div className="space-y-1.5">
            <p className="text-xs font-medium uppercase tracking-wider text-neutral-400 dark:text-neutral-500">Honest scope</p>
            <h2 className="text-2xl font-semibold tracking-tight text-[#0a0a0a] dark:text-white">
              What “proven” means — and doesn't
            </h2>
            <p className="text-sm text-neutral-500 dark:text-neutral-400 leading-relaxed">
              Proving equivalence of <em>all</em> of JavaScript would mean formalising JavaScript. Reproof instead
              defines a small subset — pure functions over integers, booleans, strings and tuples — and proves equivalence for that
              semantics. Inside the boundary the proof is machine-checked; outside it, reproof says so instead of
              guessing.
            </p>
          </div>
          <div className="grid grid-cols-1 sm:grid-cols-3 gap-2.5">
            {[
              {
                step: "proven",
                title: "∀ inputs, old = new",
                body: "Numbers are mathematical integers, not IEEE-754 floats — no NaN, no 2^53 surprises, by design.",
              },
              {
                step: "refuted",
                title: "A concrete input disagrees",
                body: "bump(0): 1 ≠ 2 is a real counterexample, evaluated in actual JavaScript. Behaviour really changed.",
              },
              {
                step: "inconclusive",
                title: "Rejected loudly, roadmap",
                body: "% / ÷, floats, mutation, loops and recursion aren't supported yet — they're errors, never silent mistranslations.",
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
          <p className="text-xs text-neutral-400 dark:text-neutral-500 leading-relaxed">
            Thirty-two worked examples — rename, extract/inline, reorder, De Morgan, a refuted behaviour change, real
            extractions from time-utils, silly-nlp, chord-ear and majesty-game — live in
            the{" "}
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

      <footer className="w-full max-w-2xl mx-auto px-6 py-8 border-t border-neutral-200 dark:border-neutral-800 flex flex-wrap items-center justify-between gap-3">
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
