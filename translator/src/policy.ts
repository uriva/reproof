// reproof.config.json: CI policies over classified changes.
//
// A config declares, per watched file + entry function, which authors may
// land a change that is NOT a proven pure refactor ("non-refactor change"):
// anyone may land a proven refactor; a behaviour change -- or a change
// reproof cannot prove -- needs an author on the list (unless the check
// explicitly opts into allowing unproven changes during rollout).
//
// Example:
// {
//   "version": 1,
//   "checks": [
//     {
//       "path": "src/pricing.ts",
//       "entry": "price",
//       "allowedNonRefactorAuthors": ["uriva", "maintainers-*", "bot@ci.example"]
//     },
//     {
//       "path": "src/scoring.ts",
//       "entry": "score",
//       "allowedNonRefactorAuthors": ["uriva"],
//       "allowInconclusive": true
//     }
//   ]
// }

export interface PolicyCheck {
  path: string;
  entry: string;
  allowedNonRefactorAuthors: string[];
  allowInconclusive: boolean;
}

export interface ReproofConfig {
  version: 1;
  checks: PolicyCheck[];
}

export class ConfigError extends Error {}

function asStringArray(value: unknown, what: string): string[] {
  if (value === undefined) return [];
  if (!Array.isArray(value) || value.some((v) => typeof v !== "string")) {
    throw new ConfigError(`${what} must be an array of strings`);
  }
  return value as string[];
}

export function parseConfig(text: string, fileName: string): ReproofConfig {
  let raw: unknown;
  try {
    raw = JSON.parse(text);
  } catch (e) {
    throw new ConfigError(`${fileName}: invalid JSON: ${e instanceof Error ? e.message : String(e)}`);
  }
  if (typeof raw !== "object" || raw === null || Array.isArray(raw)) {
    throw new ConfigError(`${fileName}: config must be a JSON object`);
  }
  const obj = raw as Record<string, unknown>;
  if (obj.version !== undefined && obj.version !== 1) {
    throw new ConfigError(`${fileName}: unsupported config version ${JSON.stringify(obj.version)} (expected 1)`);
  }
  if (!Array.isArray(obj.checks) || obj.checks.length === 0) {
    throw new ConfigError(`${fileName}: "checks" must be a non-empty array`);
  }
  const checks: PolicyCheck[] = obj.checks.map((entry, i) => {
    const what = `${fileName}: checks[${i}]`;
    if (typeof entry !== "object" || entry === null || Array.isArray(entry)) {
      throw new ConfigError(`${what} must be an object`);
    }
    const c = entry as Record<string, unknown>;
    if (typeof c.path !== "string" || c.path.trim() === "") {
      throw new ConfigError(`${what}.path must be a non-empty string (repo-relative path of the watched file)`);
    }
    if (typeof c.entry !== "string" || c.entry.trim() === "") {
      throw new ConfigError(`${what}.entry must be a non-empty string (the function to prove refactor-equivalent)`);
    }
    if (c.allowInconclusive !== undefined && typeof c.allowInconclusive !== "boolean") {
      throw new ConfigError(`${what}.allowInconclusive must be a boolean`);
    }
    return {
      path: c.path,
      entry: c.entry,
      allowedNonRefactorAuthors: asStringArray(c.allowedNonRefactorAuthors, `${what}.allowedNonRefactorAuthors`),
      allowInconclusive: c.allowInconclusive === true,
    };
  });
  return { version: 1, checks };
}

/**
 * Does any identity (author login, email, ...) match any allowed pattern?
 * Matching is case-insensitive; `*` is a wildcard (e.g. "maintainers-*",
 * "*@example.com"). Everything else matches literally.
 */
export function authorMatches(allowed: string[], identities: string[]): boolean {
  const ids = identities.map((s) => s.trim().toLowerCase()).filter(Boolean);
  if (ids.length === 0) return false;
  return allowed.some((pattern) => {
    const re = new RegExp(
      `^${pattern.trim().toLowerCase().replace(/[.*+?^${}()|[\]\\]/g, (ch) => (ch === "*" ? ".*" : `\\${ch}`))}$`,
    );
    return ids.some((id) => re.test(id));
  });
}
