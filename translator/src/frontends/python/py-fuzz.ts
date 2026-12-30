// Adversarial Python differential fuzzer for `reproof diff` and `reproof fuzz`.
//
// Executes before and after Python functions inside an isolated `python3`
// subprocess over type-guided boundary + randomized probes and reports any
// return-value or exception discrepancy in the exact `FuzzResult` shape.

import { spawnSync } from "node:child_process";
import type { FuzzResult } from "../../fuzz.js";
import { resolvePythonBinary } from "./py-ast.js";

const PY_FUZZ_SCRIPT = `
import inspect, json, random, sys, typing

payload = json.loads(sys.stdin.read())
before_src = payload["before"]
after_src = payload["after"]
before_entry = payload["beforeEntry"]
after_entry = payload["afterEntry"]

def load_fn(src, name):
    ns = {}
    exec(compile(src, "<reproof>", "exec"), ns, ns)
    if "." in name:
        cls_name, m_name = name.split(".", 1)
        cls = ns.get(cls_name)
        if cls is None:
            raise RuntimeError(f"class '{cls_name}' not found")
        fn = getattr(cls, m_name, None)
        if fn is None:
            raise RuntimeError(f"method '{name}' not found")
        return fn
    fn = ns.get(name)
    if fn is None:
        raise RuntimeError(f"function '{name}' not found")
    return fn

try:
    fn_before = load_fn(before_src, before_entry)
    fn_after = load_fn(after_src, after_entry)
except Exception as e:
    print(json.dumps({"ok": False, "tried": 0, "error": f"load failed: {type(e).__name__}: {e}"}))
    sys.exit(0)

try:
    sig = inspect.signature(fn_before)
    hints = typing.get_type_hints(fn_before)
except Exception:
    sig = inspect.signature(fn_before)
    hints = {}

rng = random.Random(42)

def gen_values(ann, depth=0):
    if depth > 2:
        return [0, ""]
    origin = typing.get_origin(ann)
    args = typing.get_args(ann)

    if ann is int:
        return [0, 1, -1, 2, -2, 7, -7, 10, -10, 42, 100, -100]
    if ann is bool:
        return [False, True]
    if ann is str:
        return ["", "a", " ", "ab", "abc", "^foo", "foo_bar", "a,b,c", "0", "hello world"]
    if ann is float:
        return [0.0, 1.0, -1.0, 0.5, -2.5]
    if ann is type(None):
        return [None]
    if origin is typing.Union or str(origin) == "<class 'types.UnionType'>":
        out = []
        for a in args:
            out.extend(gen_values(a, depth + 1)[:4])
        return out or [None]
    if origin in (list, typing.Sequence, typing.Iterable):
        elem = args[0] if args else int
        ev = gen_values(elem, depth + 1)
        return [[], [ev[0]], [ev[0], ev[min(1, len(ev) - 1)]], ev[:4], ev[:3][::-1]]
    if origin in (set, frozenset):
        elem = args[0] if args else int
        ev = gen_values(elem, depth + 1)
        ctor = frozenset if origin is frozenset else set
        return [ctor(), ctor([ev[0]]), ctor(ev[:3])]
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            ev = gen_values(args[0], depth + 1)
            return [(), (ev[0],), tuple(ev[:3])]
        if args:
            cols = [gen_values(a, depth + 1)[:3] for a in args]
            return [tuple(c[i % len(c)] for c in cols) for i in range(4)]
        return [()]
    if origin in (dict, typing.Mapping):
        kt = args[0] if len(args) > 0 else str
        vt = args[1] if len(args) > 1 else int
        kv = gen_values(kt, depth + 1)
        vv = gen_values(vt, depth + 1)
        return [{}, {kv[0]: vv[0]}, {kv[0]: vv[0], kv[min(1, len(kv)-1)]: vv[min(1, len(vv)-1)]}]
    # Untyped fallback
    return [0, 1, -1, "", "a", [], [1, 2], None, False, True]

params = [p for p in sig.parameters.values() if p.name != "self"]
if any(p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD) for p in params):
    print(json.dumps({"ok": False, "tried": 0, "error": "variadic parameters unsupported in fuzzer"}))
    sys.exit(0)

pools = [gen_values(hints.get(p.name, inspect._empty)) for p in params]

probes = []
if len(pools) == 0:
    probes.append(())
elif len(pools) == 1:
    for v in pools[0]:
        probes.append((v,))
elif len(pools) == 2:
    for a in pools[0][:8]:
        for b in pools[1][:8]:
            probes.append((a, b))
else:
    for i in range(min(12, max(len(p) for p in pools))):
        probes.append(tuple(p[i % len(p)] for p in pools))
    for _ in range(96):
        probes.append(tuple(rng.choice(p) for p in pools))

def run_one(fn, args):
    try:
        # Deep-copy mutable container args so before/after cannot mutate each other's inputs
        cloned = tuple(list(a) if isinstance(a, list) else dict(a) if isinstance(a, dict) else set(a) if isinstance(a, set) else a for a in args)
        val = fn(*cloned)
        return ("ok", val)
    except Exception as e:
        return ("exc", type(e).__name__, str(e))

def equal_res(r1, r2):
    if r1[0] != r2[0]:
        return False
    if r1[0] == "exc":
        return r1[1] == r2[1]
    v1, v2 = r1[1], r2[1]
    return type(v1) is type(v2) and v1 == v2

tried = 0
for args in probes[:160]:
    tried += 1
    r1 = run_one(fn_before, args)
    r2 = run_one(fn_after, args)
    if not equal_res(r1, r2):
        label = f"{before_entry}({', '.join(repr(a) for a in args)})"
        fmt = lambda r: repr(r[1]) if r[0] == "ok" else f"raises {r[1]}({r[2]!r})"
        print(json.dumps({
            "ok": False,
            "tried": tried,
            "discrepancy": {
                "tried": tried,
                "label": label,
                "before": fmt(r1),
                "after": fmt(r2),
            },
        }))
        sys.exit(0)

print(json.dumps({"ok": True, "tried": tried}))
`;

export function fuzzPythonSourcePairSync(
  beforeText: string,
  afterText: string,
  beforeEntry: string,
  timeoutMs = 1500,
  afterEntry?: string,
): FuzzResult {
  const bin = resolvePythonBinary();
  const res = spawnSync(bin, ["-c", PY_FUZZ_SCRIPT], {
    input: JSON.stringify({
      before: beforeText,
      after: afterText,
      beforeEntry,
      afterEntry: afterEntry ?? beforeEntry,
    }),
    timeout: Math.max(500, timeoutMs),
    encoding: "utf8",
    maxBuffer: 4 * 1024 * 1024,
  });

  if (res.error) {
    return { ok: false, tried: 0, error: `python3 fuzzer failed: ${res.error.message}` };
  }
  if (res.signal) {
    return { ok: false, tried: 0, error: `python3 fuzzer timed out (${res.signal})` };
  }
  if (res.status !== 0) {
    return { ok: false, tried: 0, error: `python3 fuzzer exited ${res.status}: ${res.stderr.trim()}` };
  }
  try {
    return JSON.parse(res.stdout) as FuzzResult;
  } catch (err) {
    return {
      ok: false,
      tried: 0,
      error: `invalid python3 fuzzer output: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

export async function fuzzPythonSourcePair(
  beforeText: string,
  afterText: string,
  beforeEntry: string,
  timeoutMs = 1500,
  afterEntry?: string,
): Promise<FuzzResult> {
  return fuzzPythonSourcePairSync(beforeText, afterText, beforeEntry, timeoutMs, afterEntry);
}
