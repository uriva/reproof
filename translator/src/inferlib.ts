// Library-function inference by execution.
//
// Reproof must not hardcode dependency semantics (see AGENTS.md). Instead,
// when a kernel uses an imported library function, reproof loads the real
// installed code and *infers* a definition for it at the use site's arity:
//
//   1. Probe: run the real function with instrumented stub arguments.
//      Stub functions return traceable tokens; data arguments are unique
//      markers. The observed call/result structure is synthesised into a
//      term over {input, data args, stub args, literals}.
//   2. Verify: the synthesised term is differentially tested against the
//      real function over a suite of realistic stub behaviours and inputs.
//      Any mismatch (or a real throw the term cannot reproduce) rejects
//      the inference loudly.
//
// If inference or verification fails, translation fails with InferError —
// reproof never guesses a library's meaning. The Lean proof that follows
// is kernel-checked modulo the inferred definitions, which is stated in
// the generated file header.
import { loadLibraryExport, LibraryLoadError } from "./libload.js";
import {
  flattenProd,
  isFunType,
  leanTypeCode,
  listType,
  sameLeanType,
  type FunLeanType,
  type LeanType,
} from "./types.js";

export class InferError extends Error {}

export type RuntimeTypePredKind = "undefined" | "nil" | "object" | "string" | "number" | "boolean";

export type Term =
  | { k: "input"; path: number[] }
  | { k: "data"; i: number; path: number[] }
  | { k: "argFn"; i: number }
  | { k: "call"; fn: Term; arg: Term }
  | { k: "lit"; v: string | number | boolean }
  | { k: "concat"; parts: Term[] }
  | { k: "array"; elems: Term[] }
  | { k: "intercalate"; sepIndex: number; prefix: string; suffix: string }
  | { k: "not"; inner: Term }
  | { k: "filter"; predArg: number }
  | { k: "boolComb"; op: "and" | "or"; fns: number[] }
  | { k: "intRange"; loArg: number; hiArg: number; loInc: boolean; hiInc: boolean }
  | { k: "eqPred"; valArg: number }
  | { k: "typePred"; pred: RuntimeTypePredKind; argIndex: number };

export type InputShapeTag =
  | "firstFunDom"
  | "firstFunBoolNot"
  | "firstFunDomList"
  | "boolComb"
  | "intRange"
  | "eqPred"
  | "stringList"
  | "string"
  | "int";

export interface InferredFunctionDef {
  kind: "direct" | "curried";
  term: Term;
  inputShape?: InputShapeTag;
  /** Concrete input type for curried defs (for translator type checking). */
  inputType?: LeanType;
}

const INT_STUB_BASE = 910000;
const INT_DATA_BASE = 920000;

// ---------------------------------------------------------------------------
// Probing
// ---------------------------------------------------------------------------

class Probe {
  private counter = 0;
  private intCounter = 0;
  private byObject = new Map<object, Term>();
  private byString = new Map<string, Term>();
  private byInt = new Map<number, Term>();

  private register(token: unknown, term: Term): void {
    if (token !== null && typeof token === "object") this.byObject.set(token as object, term);
    else if (typeof token === "string") this.byString.set(token, term);
    else if (typeof token === "number") this.byInt.set(token, term);
  }

  /** Register an externally created traceable token (used by shape probes). */
  registerToken(token: unknown, term: Term): void {
    this.register(token, term);
  }

  private tokenFor(cod: LeanType): unknown {
    const n = ++this.counter;
    if (cod === "String") return `⟦R${n}⟧`;
    if (cod === "Int") return INT_STUB_BASE + n;
    return { __reproofToken: n };
  }

  /** Instrumented stub for the i-th argument, of known function type. */
  stub(i: number, cod: LeanType): (...args: unknown[]) => unknown {
    return (...args: unknown[]) => {
      const out = this.tokenFor(cod);
      if (args.length === 1) {
        const argTerm = this.exprOf(args[0]);
        if (argTerm !== undefined) {
          this.register(out, { k: "call", fn: { k: "argFn", i }, arg: argTerm });
          return out;
        }
      }
      // Untraceable call: return an unregistered token so exprOf poisons.
      return out;
    };
  }

  /** Build a probe value of type t whose leaves map to leaf(path) terms.
   *  Composite values are registered whole as well as by components. */
  valueFor(t: LeanType, leaf: (path: number[]) => Term): unknown {
    const build = (ty: LeanType, path: number[]): unknown => {
      if (ty === "String") {
        const tok = `⟦V${++this.counter}⟧`;
        this.register(tok, leaf(path));
        return tok;
      }
      if (ty === "Int") {
        const tok = INT_DATA_BASE + ++this.intCounter;
        this.register(tok, leaf(path));
        return tok;
      }
      if (ty === "Bool") {
        const tok = { __reproofToken: `b${++this.counter}` };
        this.register(tok, leaf(path));
        return tok;
      }
      if (typeof ty !== "string" && ty.kind === "prod") {
        const comps = flattenProd(ty)!;
        const arr = comps.map((c, i) => {
          const stepPath = [...path];
          for (let j = 0; j < i; j++) stepPath.push(1);
          if (i < comps.length - 1) stepPath.push(0);
          return build(c, stepPath);
        });
        this.register(arr, leaf(path));
        return arr;
      }
      if (typeof ty !== "string" && ty.kind === "list") {
        const arr = [build(ty.elem, [...path, 0]), build(ty.elem, [...path, 1])];
        this.register(arr, leaf(path));
        return arr;
      }
      // Function-typed leaves: opaque pass-through token.
      const tok = { __reproofToken: `f${++this.counter}` };
      this.register(tok, leaf(path));
      return tok;
    };
    return build(t, []);
  }

  dataValue(t: LeanType, i: number): unknown {
    return this.valueFor(t, (path) => ({ k: "data", i, path }));
  }

  inputValue(t: LeanType): unknown {
    return this.valueFor(t, (path) => ({ k: "input", path }));
  }

  /** Synthesise a term for an observed runtime value, if traceable. */
  exprOf(v: unknown): Term | undefined {
    if (v !== null && typeof v === "object") {
      const hit = this.byObject.get(v as object);
      if (hit) return hit;
      if (Array.isArray(v)) {
        const elems: Term[] = [];
        for (const e of v) {
          const t = this.exprOf(e);
          if (t === undefined) return undefined;
          elems.push(t);
        }
        return { k: "array", elems };
      }
      return undefined;
    }
    if (typeof v === "string") {
      const hit = this.byString.get(v);
      if (hit) return hit;
      return this.parseString(v);
    }
    if (typeof v === "number") {
      return this.byInt.get(v) ?? { k: "lit", v };
    }
    if (typeof v === "boolean") return { k: "lit", v };
    return undefined;
  }

  /** Split a result string into literal runs and known token terms. */
  parseString(s: string): Term | undefined {
    const tokens = [...this.byString.entries()].filter(([tok]) => tok.length > 0 && s.includes(tok));
    if (tokens.length === 0) return { k: "lit", v: s };
    tokens.sort((a, b) => b[0].length - a[0].length);
    const parts: Term[] = [];
    let i = 0;
    let litStart = 0;
    const flushLit = (end: number): void => {
      if (end > litStart) parts.push({ k: "lit", v: s.slice(litStart, end) });
    };
    while (i < s.length) {
      const m = tokens.find(([tok]) => s.startsWith(tok, i));
      if (m) {
        flushLit(i);
        parts.push(m[1]!);
        i += m[0]!.length;
        litStart = i;
      } else {
        i++;
      }
    }
    flushLit(s.length);
    if (parts.length === 0) return { k: "lit", v: s };
    if (parts.length === 1) return parts[0]!;
    return { k: "concat", parts };
  }
}

function probeArgs(probe: Probe, argTypes: LeanType[]): unknown[] {
  return argTypes.map((t, i) => (isFunType(t) ? probe.stub(i, t.cod) : probe.dataValue(t, i)));
}

function firstFunDom(argTypes: LeanType[]): LeanType | undefined {
  for (const t of argTypes) if (isFunType(t)) return t.dom;
  return undefined;
}

function hasSingleBoolPred(argTypes: LeanType[]): boolean {
  return argTypes.length === 1 && isFunType(argTypes[0]!) && argTypes[0]!.cod === "Bool";
}

function allBoolPredSameDom(argTypes: LeanType[]): boolean {
  if (argTypes.length === 0) return false;
  const first = argTypes[0]!;
  if (!isFunType(first) || first.cod !== "Bool") return false;
  return argTypes.every((t) => isFunType(t) && t.cod === "Bool" && sameLeanType(t.dom, first.dom));
}

// Probe a variadic predicate disjunction/conjunction combinator
// ((p0, ..., pk) => x => p0(x) || ... || pk(x), or &&) using truth-table stubs.
function probeBoolComb(F: (...args: any[]) => any, argTypes: LeanType[], dom: LeanType): Term {
  const k = argTypes.length;
  const samples = sampleValues(dom);
  if (samples.length === 0) throw new InferError("boolComb probe: no sample values for domain");
  const testInputs: unknown[] = [samples[0]!];
  if (dom === "Int" || (typeof dom !== "string" && dom.kind === "charcode")) {
    testInputs.push(NaN);
  }

  const vectors: boolean[][] = [];
  if (k <= 6) {
    const total = 1 << k;
    for (let mask = 0; mask < total; mask++) {
      vectors.push(Array.from({ length: k }, (_, i) => (mask & (1 << i)) !== 0));
    }
  } else {
    vectors.push(Array(k).fill(false), Array(k).fill(true));
    for (let i = 0; i < k; i++) {
      const only = Array(k).fill(false);
      only[i] = true;
      vectors.push(only);
      const except = Array(k).fill(true);
      except[i] = false;
      vectors.push(except);
    }
    vectors.push(Array.from({ length: k }, (_, i) => i % 2 === 0));
  }

  for (const op of ["or", "and"] as const) {
    let ok = true;
    for (const bits of vectors) {
      const expected = op === "or" ? bits.some(Boolean) : bits.every(Boolean);
      for (const raw of testInputs) {
        const inp = cloneData(raw);
        const stubs = bits.map((b) => (x: unknown) => {
          if (typeof inp === "number" ? !Object.is(x, inp) : !deepEqual(x, inp)) {
            throw new Error("argument mismatch");
          }
          return b;
        });
        let mid: unknown;
        let out: unknown;
        try {
          mid = F(...stubs);
          if (typeof mid !== "function") { ok = false; break; }
          out = (mid as (x: unknown) => unknown)(inp);
        } catch {
          ok = false;
          break;
        }
        if (out !== expected) { ok = false; break; }
      }
      if (!ok) break;
    }
    if (ok) return { k: "boolComb", op, fns: argTypes.map((_, i) => i) };
  }
  throw new InferError("boolComb probe: output did not match logical disjunction or conjunction");
}

// Probe a curried integer range predicate ((lo, hi) => x => lo <(=) x && x <(=) hi)
// across all 4 endpoint inclusivity modes, reversed/empty bounds, negatives, and NaN/Infinity.
function probeIntRange(F: (...args: any[]) => any): Term {
  const modes: [boolean, boolean][] = [
    [true, false],
    [true, true],
    [false, false],
    [false, true],
  ];
  const boundPairs: [number, number][] = [
    [0, 5],
    [-5, 3],
    [10, 11],
    [5, 5],
    [10, 2],
  ];
  for (const [loInc, hiInc] of modes) {
    let ok = true;
    for (const [lo, hi] of boundPairs) {
      let mid: unknown;
      try {
        mid = F(lo, hi);
      } catch {
        ok = false;
        break;
      }
      if (typeof mid !== "function") { ok = false; break; }
      const testXs = [
        lo - 1,
        lo,
        lo + 1,
        Math.floor((lo + hi) / 2),
        hi - 1,
        hi,
        hi + 1,
        -100,
        100,
        NaN,
        -Infinity,
        Infinity,
      ];
      for (const x of testXs) {
        const expected = (loInc ? lo <= x : lo < x) && (hiInc ? x <= hi : x < hi);
        let out: unknown;
        try {
          out = (mid as (v: unknown) => unknown)(x);
        } catch {
          ok = false;
          break;
        }
        if (out !== expected) { ok = false; break; }
      }
      if (!ok) break;
    }
    if (ok) return { k: "intRange", loArg: 0, hiArg: 1, loInc, hiInc };
  }
  throw new InferError("intRange probe: output did not match any integer range predicate");
}

// Probe a curried strict-equality predicate (v => x => x === v).
// For Int, also verifies NaN -> false (distinguishing === from Object.is).
function probeEqPred(F: (...args: any[]) => any, valType: LeanType): Term {
  let cases: { vs: unknown[]; xs: unknown[] };
  if (valType === "Int") {
    cases = {
      vs: [0, 1, -1, 42, NaN],
      xs: [0, -0, 1, -1, 42, 43, NaN, Infinity, -Infinity],
    };
  } else if (valType === "String") {
    cases = {
      vs: ["", "a", "abc"],
      xs: ["", "a", "A", "abc", "ab", "0"],
    };
  } else if (valType === "Bool") {
    cases = {
      vs: [true, false],
      xs: [true, false, 1, 0, "true"],
    };
  } else {
    throw new InferError(`eqPred probe: unsupported value type ${leanTypeCode(valType)}`);
  }
  for (const v of cases.vs) {
    let mid: unknown;
    try {
      mid = F(v);
    } catch {
      throw new InferError("eqPred probe: calling function threw");
    }
    if (typeof mid !== "function") throw new InferError("eqPred probe: function did not return a function");
    for (const x of cases.xs) {
      let out: unknown;
      try {
        out = (mid as (a: unknown) => unknown)(x);
      } catch {
        throw new InferError("eqPred probe: returned function threw");
      }
      if (out !== (x === v)) throw new InferError("eqPred probe: output did not match strict equality");
    }
  }
  return { k: "eqPred", valArg: 0 };
}

// Probe a unary predicate combinator (pred => x => !pred(x)) by executing it
// with constant-true, constant-false, and a discriminating predicate across
// sample inputs of the predicate's domain.
function probeBoolNot(F: (...args: any[]) => any, dom: LeanType): Term {
  const samples = sampleValues(dom);
  if (samples.length === 0) throw new InferError("boolNot probe: no sample values for domain");
  const check = (pred: (x: unknown) => boolean, label: string): void => {
    let mid: unknown;
    try {
      mid = F(pred);
    } catch (e) {
      throw new InferError(`boolNot probe (${label}): calling function threw (${e instanceof Error ? e.message : String(e)})`);
    }
    if (typeof mid !== "function") throw new InferError("boolNot probe: function did not return a function");
    for (const raw of samples) {
      const inp = cloneData(raw);
      let out: unknown;
      try {
        out = (mid as (x: unknown) => unknown)(inp);
      } catch (e) {
        throw new InferError(`boolNot probe (${label}): returned function threw (${e instanceof Error ? e.message : String(e)})`);
      }
      if (out !== !pred(cloneData(raw))) {
        throw new InferError(`boolNot probe (${label}): output did not match boolean negation`);
      }
    }
  };
  check(() => true, "const-true");
  check(() => false, "const-false");
  const target = samples[0];
  check((x) => deepEqual(x, target), "eq-first");
  return { k: "not", inner: { k: "call", fn: { k: "argFn", i: 0 }, arg: { k: "input", path: [] } } };
}

// Probe a unary list-filter combinator (pred => xs => xs.filter(pred)) by
// executing it with constant, membership, and duplicate-preserving predicates
// across lists of lengths 0..4 and checking exact element/order preservation.
function probeFilterList(F: (...args: any[]) => any, elemType: LeanType): Term {
  const checkRun = (arr: unknown[], pred: (x: unknown) => boolean, label: string): void => {
    const snap = cloneData(arr) as unknown[];
    const expected = arr.filter((x) => pred(x));
    let mid: unknown;
    try {
      mid = F(pred);
    } catch (e) {
      throw new InferError(`filterList probe (${label}): calling function threw (${e instanceof Error ? e.message : String(e)})`);
    }
    if (typeof mid !== "function") throw new InferError("filterList probe: function did not return a function");
    let out: unknown;
    try {
      out = (mid as (x: unknown) => unknown)(arr);
    } catch (e) {
      throw new InferError(`filterList probe (${label}): returned function threw (${e instanceof Error ? e.message : String(e)})`);
    }
    if (!Array.isArray(out)) throw new InferError(`filterList probe (${label}): result is not an array`);
    if (!deepEqual(arr, snap)) throw new InferError(`filterList probe (${label}): input array was mutated`);
    if (out.length !== expected.length || out.some((el, i) => el !== expected[i])) {
      throw new InferError(`filterList probe (${label}): output did not preserve filtered elements and order`);
    }
  };

  if (elemType === "Bool") {
    const cases: unknown[][] = [[], [true], [false], [true, false], [false, true], [true, false, true], [false, true, false, true]];
    const preds: [string, (x: unknown) => boolean][] = [
      ["true", () => true],
      ["false", () => false],
      ["isTrue", (x) => x === true],
      ["isFalse", (x) => x === false],
    ];
    for (const arr of cases) {
      for (const [name, pred] of preds) checkRun(arr, pred, `bool-${name}-len${arr.length}`);
    }
    return { k: "filter", predArg: 0 };
  }

  const probe = new Probe();
  const toks = [0, 1, 2, 3].map((k) => probe.valueFor(elemType, (p) => ({ k: "input", path: [k, ...p] })));
  checkRun([], () => true, "empty-true");
  checkRun([], () => false, "empty-false");
  for (const len of [1, 2, 3]) {
    const arr = toks.slice(0, len);
    const totalMasks = 1 << len;
    for (let mask = 0; mask < totalMasks; mask++) {
      const keep = new Set<unknown>();
      for (let i = 0; i < len; i++) if ((mask & (1 << i)) !== 0) keep.add(arr[i]);
      checkRun(arr, (x) => keep.has(x), `len${len}-mask${mask}`);
    }
  }
  const arr4 = toks.slice(0, 4);
  for (const mask of [0b0000, 0b1111, 0b1010, 0b0101, 0b1001, 0b0001, 0b1000]) {
    const keep = new Set<unknown>();
    for (let i = 0; i < 4; i++) if ((mask & (1 << i)) !== 0) keep.add(arr4[i]);
    checkRun(arr4, (x) => keep.has(x), `len4-mask${mask}`);
  }
  // Distinguish filter from deduplication using duplicate elements.
  checkRun([toks[0], toks[1], toks[0]], (x) => x === toks[0], "duplicates");
  return { k: "filter", predArg: 0 };
}

// Multi-length probing for functions whose returned fn joins a string list
// by a separator data argument (the `join` shape). Verifies the pattern
// prefix ++ intercalate(sep, elems) ++ suffix at lengths 0..3; anything
// else fails this shape loudly.
function probeStringList(
  F: (...args: any[]) => any,
  argTypes: LeanType[],
): Term {
  const runs: { parts: Term[] }[] = [];
  let sepIndex = -1;
  for (const len of [0, 1, 2, 3]) {
    const probe = new Probe();
    const args = probeArgs(probe, argTypes);
    let mid: unknown;
    try {
      mid = F(...args);
    } catch (e) {
      throw new InferError(`stringList probe: calling the function threw (${e instanceof Error ? e.message : String(e)})`);
    }
    if (typeof mid !== "function") throw new InferError("stringList probe: function did not return a function");
    const arr: unknown[] = [];
    for (let j = 0; j < len; j++) {
      const tok = `⟦E${j}⟧`;
      arr.push(tok);
      probe.registerToken(tok, { k: "input", path: [j] });
    }
    probe.registerToken(arr, { k: "input", path: [] });
    let out: unknown;
    try {
      out = (mid as (...a: unknown[]) => unknown)(arr);
    } catch (e) {
      throw new InferError(`stringList probe (length ${len}): returned function threw (${e instanceof Error ? e.message : String(e)})`);
    }
    if (typeof out !== "string") throw new InferError(`stringList probe (length ${len}): result is not a string`);
    const term = probe.parseString(out);
    if (!term) throw new InferError(`stringList probe (length ${len}): result is untraceable`);
    const parts = term.k === "concat" ? term.parts : [term];
    runs.push({ parts });
  }
  const isInputElem = (t: Term, j: number): boolean => t.k === "input" && t.path.length === 1 && t.path[0] === j;
  const litText = (t: Term): string | undefined => (t.k === "lit" && typeof t.v === "string" ? t.v : undefined);

  // length 0: only prefix+suffix literals.
  const len0Text = runs[0]!.parts.map((p) => litText(p)).join("");
  if (runs[0]!.parts.some((p) => litText(p) === undefined)) throw new InferError("stringList pattern does not hold at length 0");
  // length 1: prefix? elem0 suffix?
  const p1 = runs[1]!.parts;
  const idx0 = p1.findIndex((p) => isInputElem(p, 0));
  if (idx0 < 0) throw new InferError("stringList pattern does not hold at length 1");
  const prefixParts = p1.slice(0, idx0);
  const suffixParts = p1.slice(idx0 + 1);
  if (prefixParts.some((p) => litText(p) === undefined) || suffixParts.some((p) => litText(p) === undefined)) {
    throw new InferError("stringList pattern does not hold at length 1 (non-literal affixes)");
  }
  const prefix = prefixParts.map((p) => litText(p)!).join("");
  const suffix = suffixParts.map((p) => litText(p)!).join("");
  if (len0Text !== prefix + suffix) throw new InferError("stringList pattern does not hold at length 0 vs 1");
  // lengths 2 and 3: elems separated by one repeated data term (the separator).
  let sepTerm: Term | undefined;
  for (const [runIdx, len] of [[2, 2], [3, 3]] as const) {
    const parts = runs[runIdx]!.parts;
    let expectElem = 0;
    let seenElems = 0;
    let pos = 0;
    // strip prefix literals
    while (pos < parts.length && litText(parts[pos]!) !== undefined && !isInputElem(parts[pos]!, expectElem)) pos++;
    for (; pos < parts.length; pos++) {
      const p = parts[pos]!;
      if (isInputElem(p, expectElem)) {
        seenElems++;
        expectElem++;
        continue;
      }
      if (seenElems > 0 && seenElems < len) {
        if (sepTerm === undefined) {
          if (p.k !== "data") throw new InferError("stringList separator is not a data argument");
          sepTerm = p;
        } else if (JSON.stringify(p) !== JSON.stringify(sepTerm)) {
          throw new InferError("stringList separator differs between elements");
        }
        continue;
      }
      if (litText(p) === undefined) throw new InferError("stringList pattern broken by untraceable part");
    }
    if (seenElems !== len) throw new InferError(`stringList pattern missing elements at length ${len}`);
    void runIdx;
  }
  if (!sepTerm || sepTerm.k !== "data") throw new InferError("stringList separator not identified");
  return { k: "intercalate", sepIndex: sepTerm.i, prefix, suffix };
}

function probeCurriedWith(F: (...args: any[]) => any, argTypes: LeanType[], shape: InputShapeTag): Term {
  if (shape === "stringList") return probeStringList(F, argTypes);
  if (shape === "boolComb") {
    const dom = firstFunDom(argTypes);
    if (!dom) throw new InferError("no function-typed argument to take the input type from");
    return probeBoolComb(F, argTypes, dom);
  }
  if (shape === "intRange") return probeIntRange(F);
  if (shape === "eqPred") return probeEqPred(F, argTypes[0]!);
  if (shape === "firstFunBoolNot") {
    const dom = firstFunDom(argTypes);
    if (!dom) throw new InferError("no function-typed argument to take the input type from");
    return probeBoolNot(F, dom);
  }
  if (shape === "firstFunDomList") {
    const dom = firstFunDom(argTypes);
    if (!dom) throw new InferError("no function-typed argument to take the element type from");
    return probeFilterList(F, dom);
  }
  const probe = new Probe();
  const args = probeArgs(probe, argTypes);
  let mid: unknown;
  try {
    mid = F(...args);
  } catch (e) {
    throw new InferError(`probe call threw (${e instanceof Error ? e.message : String(e)})`);
  }
  if (typeof mid !== "function") throw new InferError("function did not return a function");
  let inputType: LeanType;
  if (shape === "firstFunDom") {
    const dom = firstFunDom(argTypes);
    if (!dom) throw new InferError("no function-typed argument to take the input type from");
    inputType = dom;
  } else if (shape === "string") inputType = "String";
  else inputType = "Int";
  const input = probe.inputValue(inputType);
  let out: unknown;
  try {
    out = (mid as (...a: unknown[]) => unknown)(input);
  } catch (e) {
    throw new InferError(`returned function threw on probe input (${e instanceof Error ? e.message : String(e)})`);
  }
  const term = probe.exprOf(out);
  if (!term) throw new InferError("probe result is untraceable");
  return term;
}

// ---------------------------------------------------------------------------
// Term evaluation (JS mirror, for differential verification)
// ---------------------------------------------------------------------------

function jsToString(v: unknown): string {
  return typeof v === "string" ? v : String(v);
}

function evalRuntimeTypePred(pred: RuntimeTypePredKind, v: unknown): boolean {
  switch (pred) {
    case "undefined":
      return typeof v === "undefined";
    case "nil":
      return v === null || typeof v === "undefined";
    case "object":
      return v !== null && typeof v === "object";
    case "string":
      return typeof v === "string";
    case "number":
      return typeof v === "number";
    case "boolean":
      return typeof v === "boolean";
  }
}

function makeRuntimeTypeMatrix(): unknown[] {
  return [
    undefined,
    null,
    false,
    true,
    0,
    -0,
    1,
    -1,
    NaN,
    Infinity,
    "",
    "a",
    "undefined",
    "object",
    "string",
    Symbol("reproof"),
    () => {},
    {},
    { a: 1 },
    Object.create(null),
    [],
    [1, 2],
    0n,
    1n,
    new Date(0),
    new Error("reproof"),
    new RegExp("a"),
    new Map(),
    new Set(),
  ];
}

/** Probe a unary library function against an exhaustive JS runtime value matrix
 *  to detect exact runtime type/nullability predicates (e.g. `typeof x === 'undefined'`,
 *  `x === null || x === undefined`, `x !== null && typeof x === 'object'`, `typeof x === 'string'`).
 *  Never conflates `isPlainObject` (false on arrays/Date) or `isNonEmptyString` (false on "")
 *  with the primitive/object runtime predicates. */
function probeRuntimeTypePred(F: (...args: any[]) => any): RuntimeTypePredKind | undefined {
  const samples = makeRuntimeTypeMatrix();
  const observed: boolean[] = [];
  for (const s of samples) {
    let out: unknown;
    try {
      out = F(s);
    } catch {
      return undefined;
    }
    if (typeof out !== "boolean") return undefined;
    observed.push(out);
  }
  const kinds: RuntimeTypePredKind[] = ["undefined", "nil", "object", "string", "number", "boolean"];
  for (const kind of kinds) {
    if (samples.every((s, idx) => observed[idx] === evalRuntimeTypePred(kind, s))) {
      return kind;
    }
  }
  return undefined;
}

export function evalTerm(term: Term, env: { args: unknown[]; input: unknown }): unknown {
  const atPath = (base: unknown, path: number[]): unknown => {
    let v = base;
    for (const idx of path) v = (v as unknown[])[idx];
    return v;
  };
  switch (term.k) {
    case "input":
      return atPath(env.input, term.path);
    case "data":
      return atPath(env.args[term.i], term.path);
    case "argFn":
      return env.args[term.i];
    case "lit":
      return term.v;
    case "call": {
      const f = evalTerm(term.fn, env) as (...a: unknown[]) => unknown;
      return f(evalTerm(term.arg, env));
    }
    case "concat":
      return term.parts.map((p) => jsToString(evalTerm(p, env))).join("");
    case "array":
      return term.elems.map((e) => evalTerm(e, env));
    case "intercalate": {
      const xs = env.input as unknown[];
      const sep = env.args[term.sepIndex];
      return term.prefix + xs.map(jsToString).join(jsToString(sep)) + term.suffix;
    }
    case "not":
      return !evalTerm(term.inner, env);
    case "filter": {
      const xs = env.input as unknown[];
      const pred = env.args[term.predArg] as (x: unknown) => boolean;
      return xs.filter((x) => pred(x));
    }
    case "boolComb": {
      for (const i of term.fns) {
        const fn = env.args[i] as (x: unknown) => unknown;
        const r = Boolean(fn(env.input));
        if (term.op === "or" && r) return true;
        if (term.op === "and" && !r) return false;
      }
      return term.op === "and";
    }
    case "intRange": {
      const lo = env.args[term.loArg] as number;
      const hi = env.args[term.hiArg] as number;
      const x = env.input as number;
      return (term.loInc ? lo <= x : lo < x) && (term.hiInc ? x <= hi : x < hi);
    }
    case "eqPred":
      return env.input === env.args[term.valArg];
    case "typePred":
      return evalRuntimeTypePred(term.pred, env.args[term.argIndex]);
  }
}

// ---------------------------------------------------------------------------
// Differential verification against the real function
// ---------------------------------------------------------------------------

function sampleValues(t: LeanType): unknown[] {
  if (t === "Int") return [0, 2, -1, 7];
  if (typeof t !== "string" && t.kind === "charcode") return [0, 2, -1, 7, NaN];
  if (t === "String") return ["", "a", "hi", "0"];
  if (t === "Bool") return [true, false];
  if (typeof t !== "string" && t.kind === "prod") {
    const comps = flattenProd(t)!;
    const compSamples = comps.map((c) => sampleValues(c).slice(0, comps.length > 2 ? 2 : 6));
    const out: unknown[] = [];
    const build = (idx: number, acc: unknown[]): void => {
      if (out.length >= 6) return;
      if (idx === comps.length) {
        out.push(acc.slice());
        return;
      }
      for (const v of compSamples[idx]!) {
        acc.push(v);
        build(idx + 1, acc);
        acc.pop();
      }
    };
    build(0, []);
    return out;
  }
  if (typeof t !== "string" && t.kind === "list") {
    const s = sampleValues(t.elem);
    return [[], [s[0]], [s[0], s[1]], [s[0], s[1], s[2]]];
  }
  return [];
}

function fnVariants(ft: FunLeanType): ((...args: any[]) => any)[] {
  const { dom, cod } = ft;
  const out: ((...args: any[]) => any)[] = [];
  const codSamples = sampleValues(cod);
  if (cod === "Bool") {
    out.push(() => true, () => false);
    if (dom === "String") out.push((x: string) => x.length > 0);
    else if (dom === "Int" || (typeof dom !== "string" && dom.kind === "charcode")) out.push((x: number) => x > 0);
    else if (dom === "Bool") out.push((x: boolean) => !x);
    else {
      const domSamples = sampleValues(dom);
      if (domSamples.length) out.push((x: unknown) => deepEqual(x, domSamples[0]));
    }
    return out;
  }
  if (codSamples.length) out.push(() => codSamples[0]);
  if (sameLeanType(dom, cod)) out.push((x: any) => x);
  if (dom === "String" && cod === "String") out.push((x: string) => x + "!", (x: string) => x + x);
  else if (dom === "Int" && cod === "Int") out.push((x: number) => x + 1, (x: number) => x * 2);
  else if (dom === "String" && cod === "Int") out.push((x: string) => x.length);
  else if (dom === "Int" && cod === "String") out.push((x: number) => String(x));
  return out.slice(0, 3);
}

function deepEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a !== typeof b) return false;
  if (Array.isArray(a) && Array.isArray(b)) {
    return a.length === b.length && a.every((x, i) => deepEqual(x, b[i]));
  }
  return false;
}

const cloneData = (v: unknown): unknown =>
  v === undefined || v === null || typeof v !== "object" ? v : JSON.parse(JSON.stringify(v));

function verifyAgainstReal(
  F: (...args: any[]) => any,
  def: InferredFunctionDef,
  argTypes: LeanType[],
): boolean {
  if (def.kind === "direct" && def.term.k === "typePred") {
    const pred = def.term.pred;
    for (const v of makeRuntimeTypeMatrix()) {
      let realOut: unknown;
      try {
        realOut = (F as any)(v);
      } catch {
        return false;
      }
      if (realOut !== evalRuntimeTypePred(pred, v)) return false;
    }
    return true;
  }
  const perArg: unknown[][] = argTypes.map((t) => {
    if (isFunType(t)) return fnVariants(t);
    return sampleValues(t);
  });
  if (perArg.some((v) => v.length === 0)) return false;
  const inputSamples = def.kind === "curried" ? sampleValues(def.inputType!) : [undefined];
  if (inputSamples.length === 0) return false;

  // Cartesian product, deterministically thinned to <= 160 scenarios.
  let scenarios: { args: unknown[]; input: unknown }[] = [{ args: [], input: undefined }];
  for (let i = 0; i < argTypes.length; i++) {
    const next: typeof scenarios = [];
    for (const s of scenarios) for (const v of perArg[i]!) next.push({ args: [...s.args, v], input: s.input });
    scenarios = next;
  }
  scenarios = scenarios.flatMap((s) => inputSamples.map((inp) => ({ args: s.args, input: inp })));
  if (scenarios.length > 160) {
    const step = scenarios.length / 160;
    scenarios = Array.from({ length: 160 }, (_, i) => scenarios[Math.floor(i * step)]!);
  }

  for (const sc of scenarios) {
    const realArgs = sc.args.map((a) => (typeof a === "function" ? a : cloneData(a)));
    const realInput = cloneData(sc.input);
    let realOut: unknown;
    let realThrew = false;
    try {
      realOut = def.kind === "curried" ? (F as any)(...realArgs)(realInput) : (F as any)(...realArgs);
    } catch {
      realThrew = true;
    }
    let mirrorOut: unknown;
    let mirrorThrew = false;
    try {
      mirrorOut = evalTerm(def.term, { args: sc.args, input: sc.input });
    } catch {
      mirrorThrew = true;
    }
    if (realThrew || mirrorThrew) {
      if (realThrew || mirrorThrew) return false;
    }
    if (typeof realOut === "function" || typeof mirrorOut === "function") return false;
    if (!deepEqual(realOut, mirrorOut)) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

const definitionCache = new Map<string, InferredFunctionDef>();

export function inferLibraryFunction(
  spec: string,
  name: string,
  argTypes: LeanType[],
  fromDir: string,
): InferredFunctionDef {
  const key = `${spec}#${name}#(${argTypes.map(leanTypeCode).join(", ")})`;
  const cached = definitionCache.get(key);
  if (cached) return cached;
  const fail = (msg: string): never => {
    throw new InferError(`could not infer '${name}' from '${spec}': ${msg}`);
  };

  let F: unknown;
  try {
    F = loadLibraryExport(spec, name, fromDir);
  } catch (e) {
    if (e instanceof LibraryLoadError) fail(e.message);
    throw e;
  }
  if (typeof F !== "function") fail(`'${name}' is not a function in '${spec}'`);
  const Fn = F as (...args: any[]) => any;

  let def: InferredFunctionDef | undefined;
  // For unary calls, first check if the real function is an exact JS runtime
  // type/nullability predicate (before direct probing collapses it to a constant literal).
  if (argTypes.length === 1) {
    const pred = probeRuntimeTypePred(Fn);
    if (pred) {
      def = { kind: "direct", term: { k: "typePred", pred, argIndex: 0 } };
    }
  }
  // Direct probe: does F(args...) return data or a function?
  if (!def) {
    const probe = new Probe();
    const args = probeArgs(probe, argTypes);
    let out: unknown;
    let threw = false;
    try {
      out = Fn(...args);
    } catch {
      threw = true;
    }
    if (!threw && typeof out !== "function") {
      const term = probe.exprOf(out);
      if (!term) fail("direct probe result is untraceable");
      def = { kind: "direct", term: term! };
    }
  }
  if (!def) {
    const shapes: InputShapeTag[] = [];
    const fd = firstFunDom(argTypes);
    if (allBoolPredSameDom(argTypes) && argTypes.length >= 2) {
      shapes.push("boolComb");
    }
    if (fd) {
      shapes.push("firstFunDom");
      if (hasSingleBoolPred(argTypes)) shapes.push("firstFunBoolNot", "firstFunDomList", "boolComb");
    }
    if (argTypes.length === 2 && argTypes[0] === "Int" && argTypes[1] === "Int") {
      shapes.push("intRange");
    }
    if (argTypes.length === 1 && (argTypes[0] === "Int" || argTypes[0] === "String" || argTypes[0] === "Bool")) {
      shapes.push("eqPred");
    }
    shapes.push("stringList", "string", "int");
    const errors: string[] = [];
    for (const shape of shapes) {
      try {
        const term = probeCurriedWith(Fn, argTypes, shape);
        const inputType =
          shape === "firstFunDom" || shape === "firstFunBoolNot" || shape === "boolComb"
            ? fd
            : shape === "firstFunDomList"
              ? listType(fd!)
              : shape === "stringList"
                ? listType("String")
                : shape === "string"
                  ? ("String" as LeanType)
                  : shape === "eqPred"
                    ? argTypes[0]!
                    : ("Int" as LeanType);
        const candidate: InferredFunctionDef = { kind: "curried", term, inputShape: shape, inputType };
        if (!verifyAgainstReal(Fn, candidate, argTypes)) {
          errors.push(`${shape}: failed differential verification`);
          continue;
        }
        def = candidate;
        break;
      } catch (e) {
        errors.push(`${shape}: ${e instanceof Error ? e.message : String(e)}`);
      }
    }
    if (!def) fail(`no probe shape produced a traceable definition (${errors.join("; ")})`);
    definitionCache.set(key, def!);
    return def!;
  }

  const finalDef: InferredFunctionDef = def!;
  if (!verifyAgainstReal(Fn, finalDef, argTypes)) {
    fail("inferred definition failed differential verification against the real library");
  }
  definitionCache.set(key, finalDef);
  return finalDef;
}
