// Lean file generation + proof search.
//
// A generated file is plain core-Lean (no imports, no Mathlib):
//
//   def old_score (points : Int) (bonus : Int) : Int := ...
//   def new_score (points : Int) (bonus : Int) : Int := ...
//   theorem old_score_equiv_new_score : forall ...
//     old_score x y = new_score x y := by <tactic>
//
// The kernel checks the final proof whatever tactic found it; the search
// below is just a list of heuristics tried in order until `lean` accepts one.
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { leanTypeCode, type ParamMeta, type TranslatedUnit } from "./translate.js";
import { collectOpaqueTypes, isAsyncType, isListType, isOptionType, isTaggedUnionType, isTypeofUnionType } from "./types.js";

/** A bounded-domain hypothesis for one entry parameter (by Lean name):
 *  the theorem becomes ∀ …, lo ≤ p → p ≤ hi → old … = new …. */
export interface ParamBound {
  leanName: string;
  lo: number;
  hi: number;
}

const LOOP_LEMMAS = [
  "tsFlatten_map_singleton",
  "tsFlatten_singleton_id",
  "tsFoldl_filter",
  "tsFoldl_filter_neg",
  "tsFoldl_filter_prop",
  "tsFoldl_filter_neg_prop",
  "tsFoldl_append_id",
  "tsFoldl_append_filter",
  "tsFoldl_append_filter_prop",
  "tsFoldl_append_map",
  "tsFoldl_append_filter_map",
  "tsFoldl_append_filter_map_prop",
  "tsFoldl_append_flatMap",
  "tsFoldl_partition",
  "tsFoldl_partition_swap",
  "tsFoldl_partition_map_prop",
  "tsFoldl_partition_first_rest",
  "tsOption_neq_none_eq_getD",
  "tsOption_not_eq_none_eq_getD",
  "tsOption_eq_none_eq_getD",
  "tsRange_shift",
  "tsRange_map_add",
  "tsRangeDown_map_sub",
  "tsFoldl_break_find",
  "tsFoldl_break_find_prop",
  "tsListFindIndex_ge_zero_iff",
  "tsListFindIndex_ge_zero_prop",
  "tsListFindIndex_lt_zero_iff",
  "tsListFindIndex_lt_zero_prop",
  "tsListSlice_drop",
  "tsFoldl_early_orElse",
  "tsFoldl_early_false_all",
  "tsFoldl_early_false_all_none",
  "tsFoldl_early_false_all_not",
  "tsFoldl_early_false_all_map",
  "tsFoldl_early_false_all_prop",
  "tsFoldl_early_false_all_not_prop",
  "tsFoldl_early_true_any",
  "tsFoldl_early_true_any_none",
  "tsFoldl_early_true_any_map",
  "tsFoldl_early_true_any_prop",
  "tsFoldl_early_find",
  "tsFoldl_early_find_prop",
  "tsFoldl_or_any",
  "tsFoldl_or_any_r",
  "tsFoldl_and_all",
  "tsFoldl_and_all_r",
  "tsFoldl_any_bool",
  "tsFoldl_any_prop",
  "tsFoldl_all_bool",
  "tsFoldl_all_not_bool",
  "tsFoldl_all_not_prop",
  "tsFoldl_break_any",
  "tsFoldl_break_any_prop",
  "tsFoldl_break_all",
  "tsFoldl_break_all_not",
  "tsFoldl_break_all_prop",
  "tsFoldl_append_filter_neg",
  "tsFoldl_append_filter_neg_prop",
  "tsFoldl_append_filter_neg_map",
  "tsFoldl_append_filter_neg_map_prop",
  "tsList_filter_filter",
  "tsList_any_map",
  "tsList_all_map",
  "tsList_any_filter",
  "tsList_all_filter",
  "tsStringCharCodeAt_singleton",
  "tsBool_ite_false",
  "tsBool_ite_true",
  "tsBool_ite_not_false",
  "tsOption_orElse_none",
  "tsOption_map_eq_match",
  "tsOption_map_eq_elim",
  "tsListFind?_cons",
  "List.find?_nil",
  "tsOption_map_ite",
  "tsOption_bind_ite",
  "tsOption_getD_ite",
  "tsOption_elim_ite",
  "tsOption_or_ite",
  "tsOption_or_some",
  "tsOption_or_none",
  "tsFoldl_isSome_cons",
  "tsFoldl_match_cons",
  "tsIte_or",
  "tsFloorDiv",
  "tsCeilDiv",
  "tsRem",
  "Int.le_max_left",
  "Int.le_max_right",
  "Int.ediv_nonneg",
  "Int.ediv_ediv_of_nonneg",
  "String.append_eq_empty_iff",
  "tsStringIncludes_iff_indexOf",
  "tsStringIndexOf_ge_neg_one",
  "tsStringIndexOf_eq_neg_one_iff",
  "tsStringIndexOf_neq_neg_one_iff",
  "tsListGetD_eq_getD_tsListGet",
];

const ASYNC_DEFS = [
  "tsIsPromise",
  "tsWrapPromise",
  "tsThen",
  "tsThenPure",
  "tsCatch",
  "tsPromiseAll",
  "tsPromiseAll2",
  "tsAnyPromise",
  "tsUnwrapSyncList",
];

const EXCEPT_DEFS = [
  "Except.bind",
  "tsErrTruthy",
];

function mergeEntryAbstractParams(oAbs: ParamMeta[] = [], nAbs: ParamMeta[] = []): ParamMeta[] {
  const seen = new Set<string>();
  const out: ParamMeta[] = [];
  for (const p of [...oAbs, ...nAbs]) {
    if (seen.has(p.leanName)) continue;
    seen.add(p.leanName);
    out.push(p);
  }
  return out;
}

export function buildLeanFile(oldUnit: TranslatedUnit, newUnit: TranslatedUnit, proofBody: string, bounds: ParamBound[] = []): string {
  const o = oldUnit.entry;
  const n = newUnit.entry;
  const opaqueNames = new Set<string>();
  for (const fn of [...oldUnit.functions, ...newUnit.functions]) {
    for (const p of fn.abstractParams ?? []) collectOpaqueTypes(p.type, opaqueNames);
    for (const p of fn.params) collectOpaqueTypes(p.type, opaqueNames);
    collectOpaqueTypes(fn.returnType, opaqueNames);
  }
  const opaqueDecls = [...opaqueNames].sort().map((name) => `opaque TsOpaque_${name} : Type`).join("\n");
  const allAbstracts = mergeEntryAbstractParams(o.abstractParams, n.abstractParams);
  const allParams = [...allAbstracts, ...o.params];
  const binders = allParams.map((p) => `(${p.leanName} : ${leanTypeCode(p.type)})`).join(" ");
  const oldVars = [...(o.abstractParams ?? []), ...o.params].map((p) => p.leanName).join(" ");
  const newVars = [...(n.abstractParams ?? []), ...o.params].map((p) => p.leanName).join(" ");
  const oldApp = oldVars ? `${o.leanName} ${oldVars}` : o.leanName;
  const newApp = newVars ? `${n.leanName} ${newVars}` : n.leanName;
  const theoremName = `${o.leanName}_equiv_${n.leanName}`;
  const hyps = bounds.map((b) => `${b.lo} ≤ ${b.leanName} → ${b.leanName} ≤ ${b.hi} →`).join(" ");
  const usesSort = oldUnit.defsCode.includes("tsListSort") || newUnit.defsCode.includes("tsListSort");
  const sortPrelude: string[] = usesSort
    ? [
        "-- ES2019+ stable sort with a pure numeric comparator.",
        "-- For consistent comparators (strict weak orders on the list elements),",
        "-- `tsStableSortCore` computes the unique spec-mandated stable sorted list.",
        "-- For inconsistent comparators (implementation-defined in JS), `tsListSort`",
        "-- delegates to a universally quantified `implSort` over the 3-way sign matrix.",
        "def tsCmpSign (n : Int) : Int :=",
        "  if n < 0 then -1 else if n > 0 then 1 else 0",
        "",
        "def tsCmpConsistent {α : Type} (s : α → α → Int) (xs : List α) : Bool :=",
        "  xs.all (fun x =>",
        "    decide (s x x = 0) &&",
        "    xs.all (fun y =>",
        "      decide (s x y = -(s y x)) &&",
        "      xs.all (fun z =>",
        "        decide (¬(s x y ≤ 0 ∧ s y z ≤ 0) ∨ s x z ≤ 0))))",
        "",
        "def tsCmpMatrix {α : Type} (s : α → α → Int) (xs : List α) : List (List Int) :=",
        "  xs.map (fun x => xs.map (fun y => s x y))",
        "",
        "def tsSortInsert {α : Type} (s : α → α → Int) (x : α) : List α → List α",
        "  | [] => [x]",
        "  | y :: ys => if s x y ≤ 0 then x :: y :: ys else y :: tsSortInsert s x ys",
        "",
        "def tsStableSortCore {α : Type} (s : α → α → Int) : List α → List α",
        "  | [] => []",
        "  | x :: xs => tsSortInsert s x (tsStableSortCore s xs)",
        "",
        "def tsListSort {α : Type} (implSort : List (List Int) → List α → List α)",
        "    (cmp : α → α → Int) (xs : List α) : List α :=",
        "  match xs with",
        "  | [] => []",
        "  | [x] => [x]",
        "  | _ =>",
        "    let s := fun a b => tsCmpSign (cmp a b)",
        "    if tsCmpConsistent s xs then tsStableSortCore s xs else implSort (tsCmpMatrix s xs) xs",
        "",
        "theorem tsSortInsert_mem {α : Type} (s : α → α → Int) (x : α) (ys : List α) (z : α) :",
        "    z ∈ tsSortInsert s x ys ↔ z = x ∨ z ∈ ys := by",
        "  induction ys with",
        "  | nil => simp [tsSortInsert]",
        "  | cons y ys ih =>",
        "    unfold tsSortInsert",
        "    split",
        "    · simp [List.mem_cons]",
        "    · simp [List.mem_cons, ih, or_left_comm]",
        "",
        "theorem tsStableSortCore_mem {α : Type} (s : α → α → Int) (xs : List α) (z : α) :",
        "    z ∈ tsStableSortCore s xs ↔ z ∈ xs := by",
        "  induction xs with",
        "  | nil => simp [tsStableSortCore]",
        "  | cons x xs ih =>",
        "    simp [tsStableSortCore, tsSortInsert_mem, ih]",
        "",
        "theorem tsSortInsert_congr {α : Type} {s1 s2 : α → α → Int} {x : α} {ys : List α}",
        "    (h : ∀ y, y ∈ ys → s1 x y = s2 x y) :",
        "    tsSortInsert s1 x ys = tsSortInsert s2 x ys := by",
        "  induction ys with",
        "  | nil => rfl",
        "  | cons y ys ih =>",
        "    simp only [tsSortInsert]",
        "    rw [h y (List.mem_cons_self ..)]",
        "    split",
        "    · rfl",
        "    · congr 1",
        "      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))",
        "",
        "theorem tsStableSortCore_congr {α : Type} {s1 s2 : α → α → Int} {xs : List α}",
        "    (h : ∀ x y, x ∈ xs → y ∈ xs → s1 x y = s2 x y) :",
        "    tsStableSortCore s1 xs = tsStableSortCore s2 xs := by",
        "  induction xs with",
        "  | nil => rfl",
        "  | cons x xs ih =>",
        "    simp only [tsStableSortCore]",
        "    have htail : tsStableSortCore s1 xs = tsStableSortCore s2 xs :=",
        "      ih (fun a b ha hb => h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))",
        "    rw [htail]",
        "    exact tsSortInsert_congr (fun y hy =>",
        "      h x y (List.mem_cons_self ..) (List.mem_cons_of_mem _ ((tsStableSortCore_mem s2 xs y).mp hy)))",
        "",
        "theorem tsList_all_congr {α : Type} {xs : List α} {p q : α → Bool}",
        "    (h : ∀ x, x ∈ xs → p x = q x) : xs.all p = xs.all q := by",
        "  induction xs with",
        "  | nil => rfl",
        "  | cons x xs ih =>",
        "    simp only [List.all_cons]",
        "    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]",
        "",
        "theorem tsCmpConsistent_congr {α : Type} {s1 s2 : α → α → Int} {xs : List α}",
        "    (h : ∀ x y, x ∈ xs → y ∈ xs → s1 x y = s2 x y) :",
        "    tsCmpConsistent s1 xs = tsCmpConsistent s2 xs := by",
        "  unfold tsCmpConsistent",
        "  apply tsList_all_congr",
        "  intro x hx",
        "  rw [h x x hx hx]",
        "  congr 1",
        "  apply tsList_all_congr",
        "  intro y hy",
        "  rw [h x y hx hy, h y x hy hx]",
        "  congr 1",
        "  apply tsList_all_congr",
        "  intro z hz",
        "  rw [h y z hy hz, h x z hx hz]",
        "",
        "theorem tsCmpMatrix_congr {α : Type} {s1 s2 : α → α → Int} {xs : List α}",
        "    (h : ∀ x y, x ∈ xs → y ∈ xs → s1 x y = s2 x y) :",
        "    tsCmpMatrix s1 xs = tsCmpMatrix s2 xs := by",
        "  unfold tsCmpMatrix",
        "  apply List.map_congr_left",
        "  intro x hx",
        "  apply List.map_congr_left",
        "  intro y hy",
        "  exact h x y hx hy",
        "",
        "theorem tsListSort_congr {α : Type}",
        "    (implSort : List (List Int) → List α → List α)",
        "    (cmp1 cmp2 : α → α → Int) (xs : List α)",
        "    (h : ∀ x y, x ∈ xs → y ∈ xs → tsCmpSign (cmp1 x y) = tsCmpSign (cmp2 x y)) :",
        "    tsListSort implSort cmp1 xs = tsListSort implSort cmp2 xs := by",
        "  cases xs with",
        "  | nil => rfl",
        "  | cons a rest =>",
        "    cases rest with",
        "    | nil => rfl",
        "    | cons b tl =>",
        "      unfold tsListSort",
        "      dsimp only",
        "      rw [tsCmpConsistent_congr h, tsStableSortCore_congr h, tsCmpMatrix_congr h]",
        "",
        "theorem tsListSort_congr2 {α : Type}",
        "    (implSort : List (List Int) → List α → List α)",
        "    {cmp1 cmp2 : α → α → Int} {xs1 xs2 : List α}",
        "    (hxs : xs1 = xs2)",
        "    (hcmp : ∀ x y, x ∈ xs2 → y ∈ xs2 → tsCmpSign (cmp1 x y) = tsCmpSign (cmp2 x y)) :",
        "    tsListSort implSort cmp1 xs1 = tsListSort implSort cmp2 xs2 := by",
        "  subst hxs",
        "  exact tsListSort_congr implSort cmp1 cmp2 xs1 hcmp",
        "",
        "theorem tsCmpConsistent_of_key {α : Type} (key : α → Int) (xs : List α) :",
        "    tsCmpConsistent (fun a b => tsCmpSign (key a - key b)) xs = true := by",
        "  unfold tsCmpConsistent tsCmpSign",
        "  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]",
        "  intro x _",
        "  refine ⟨by omega, fun y _ => ⟨by split <;> split <;> omega, fun z _ => by",
        "    split <;> split <;> split <;> omega⟩⟩",
        "",
        "theorem tsStableSortCore_length {α : Type} (s : α → α → Int) (xs : List α) :",
        "    (tsStableSortCore s xs).length = xs.length := by",
        "  have hins : ∀ (x : α) (ys : List α), (tsSortInsert s x ys).length = ys.length + 1 := by",
        "    intro x ys; induction ys with",
        "    | nil => rfl",
        "    | cons y ys ih => unfold tsSortInsert; split <;> simp [ih]",
        "  induction xs with",
        "  | nil => rfl",
        "  | cons x xs ih => simp [tsStableSortCore, hins, ih]",
        "",
        "theorem tsListSort_length_of_key {α : Type}",
        "    (implSort : List (List Int) → List α → List α)",
        "    (key : α → Int) (xs : List α) :",
        "    (tsListSort implSort (fun a b => key a - key b) xs).length = xs.length := by",
        "  cases xs with",
        "  | nil => rfl",
        "  | cons a rest =>",
        "    cases rest with",
        "    | nil => rfl",
        "    | cons b tl =>",
        "      unfold tsListSort",
        "      dsimp only",
        "      rw [tsCmpConsistent_of_key]",
        "      simp [tsStableSortCore_length]",
        "",
      ]
    : [];
  const stmt = binders
    ? `theorem ${theoremName} : ∀ ${binders}, ${hyps} ${oldApp} = ${newApp} := ${proofBody}`
    : `theorem ${theoremName} : ${oldApp} = ${newApp} := ${proofBody}`;
  return [
    "-- Generated by reproof from the 'before' (old_) and 'after' (new_) TypeScript sources.",
    "-- Semantics: reproof subset -- pure functions over mathematical integers, booleans,",
    "-- strings, tuples, records, lists, options, structured loops, and algebraic TsAsync.",
    "-- Helper defs and lemmas below are all kernel-checked in core Lean (zero axioms).",
    "-- Imported library functions are translated from definitions inferred by executing",
    "-- the installed library code and differentially verified against it (see",
    "-- translator/src/inferlib.ts); this proof is kernel-checked modulo those inferred",
    "-- library definitions.",
    "-- Do not edit by hand; regenerate with: npm run prove -- ...",
    "",
    "def tsPadRepeat (fill : String) : Nat → String",
    "  | 0 => \"\"",
    "  | n + 1 => fill ++ tsPadRepeat fill n",
    "",
    "def tsPadStart (s : String) (targetLen : Int) (fill : String) : String :=",
    "  let need := targetLen - (s.length : Int)",
    "  if need ≤ 0 then s",
    "  else ((tsPadRepeat fill need.toNat).take need.toNat).toString ++ s",
    "",
    "def tsIntercalate (sep : String) : List String → String",
    "  | [] => \"\"",
    "  | [x] => x",
    "  | x :: y :: ys => x ++ sep ++ tsIntercalate sep (y :: ys)",
    "",
    "def tsStringSplit (s sep : String) : List String :=",
    "  if sep = \"\" then s.toList.map String.singleton else s.splitOn sep",
    "",
    "-- Note: string indexing, .indexOf, .includes, and .charCodeAt operate on",
    "-- Lean Unicode scalar values (Char). This matches JS UTF-16 code units for",
    "-- BMP strings (code points <= U+FFFF, including ASCII); non-BMP surrogate",
    "-- pairs are outside the exact UTF-16 model.",
    "def tsListIsPrefix {α : Type} [DecidableEq α] : List α → List α → Bool",
    "  | [], _ => true",
    "  | _ :: _, [] => false",
    "  | p :: ps, x :: xs => decide (p = x) && tsListIsPrefix ps xs",
    "",
    "def tsListIndexOfFrom {α : Type} [DecidableEq α] (needle : List α) : List α → Int → Int",
    "  | [], _ => -1",
    "  | c :: rest, idx =>",
    "    if tsListIsPrefix needle (c :: rest) then idx",
    "    else tsListIndexOfFrom needle rest (idx + 1)",
    "",
    "def tsStringIndexOf (s needle : String) (fromIdx : Int) : Int :=",
    "  let chars := s.toList",
    "  let n : Int := (chars.length : Int)",
    "  let start : Int := max 0 (min fromIdx n)",
    "  let nChars := needle.toList",
    "  if nChars.isEmpty then start",
    "  else tsListIndexOfFrom nChars (chars.drop start.toNat) start",
    "",
    "def tsStringIncludes (s needle : String) : Bool :=",
    "  decide (tsStringIndexOf s needle 0 ≥ 0)",
    "",
    "def tsStringGet (s : String) (i : Int) : Option String :=",
    "  if i < 0 then none",
    "  else match s.toList[i.toNat]? with",
    "    | some c => some (String.singleton c)",
    "    | none => none",
    "",
    "theorem tsListIsPrefix_iff {α : Type} [DecidableEq α] (p s : List α) :",
    "    tsListIsPrefix p s = true ↔ p <+: s := by",
    "  induction p generalizing s with",
    "  | nil => simp [tsListIsPrefix]",
    "  | cons a as ih =>",
    "    cases s with",
    "    | nil => simp [tsListIsPrefix]",
    "    | cons b bs => simp [tsListIsPrefix, ih]",
    "",
    "theorem tsStringStartsWith_eq_isPrefix (s p : String) :",
    "    s.startsWith p = tsListIsPrefix p.toList s.toList := by",
    "  apply Bool.eq_iff_iff.mpr",
    "  rw [String.startsWith_string_iff, tsListIsPrefix_iff]",
    "",
    "theorem tsSingleton_eq_iff (c : Char) (s : String) :",
    "    (String.singleton c = s) ↔ ([c] = s.toList) := by",
    "  constructor",
    "  · intro h; rw [← h, String.toList_singleton]",
    "  · intro h; rw [← String.ofList_toList (s := String.singleton c), String.toList_singleton, h, String.ofList_toList]",
    "",
    "def tsStringCharCodeAt (s : String) (i : Int) : Option Int :=",
    "  if i < 0 then none",
    "  else match s.toList[i.toNat]? with",
    "    | some c => some (c.toNat : Int)",
    "    | none => none",
    "",
    "theorem tsStringIncludes_iff_indexOf (s needle : String) :",
    "    tsStringIncludes s needle = decide (tsStringIndexOf s needle 0 ≥ 0) := rfl",
    "",
    "theorem tsListIndexOfFrom_ge_neg_one {α : Type} [DecidableEq α] (needle : List α) :",
    "    ∀ (haystack : List α) (idx : Int), -1 ≤ idx → -1 ≤ tsListIndexOfFrom needle haystack idx",
    "  | [], _, _ => Int.le_refl (-1)",
    "  | c :: rest, idx, h => by",
    "    unfold tsListIndexOfFrom",
    "    split",
    "    · exact h",
    "    · exact tsListIndexOfFrom_ge_neg_one needle rest (idx + 1) (by omega)",
    "",
    "theorem tsStringIndexOf_ge_neg_one (s needle : String) (fromIdx : Int) :",
    "    -1 ≤ tsStringIndexOf s needle fromIdx := by",
    "  unfold tsStringIndexOf",
    "  dsimp",
    "  split",
    "  · omega",
    "  · exact tsListIndexOfFrom_ge_neg_one _ _ _ (by omega)",
    "",
    "theorem tsStringIndexOf_eq_neg_one_iff (s needle : String) (fromIdx : Int) :",
    "    (tsStringIndexOf s needle fromIdx = -1) ↔ (tsStringIndexOf s needle fromIdx < 0) := by",
    "  have h := tsStringIndexOf_ge_neg_one s needle fromIdx; omega",
    "",
    "theorem tsStringIndexOf_neq_neg_one_iff (s needle : String) (fromIdx : Int) :",
    "    (tsStringIndexOf s needle fromIdx ≠ -1) ↔ (tsStringIndexOf s needle fromIdx ≥ 0) := by",
    "  have h := tsStringIndexOf_ge_neg_one s needle fromIdx; omega",
    "",
    "def tsSlice (s : String) (start : Int) (stop : Int) : String :=",
    "  let n := (s.length : Int)",
    "  let lo := if start < 0 then max (n + start) 0 else min start n",
    "  let hi := if stop < 0 then max (n + stop) 0 else min stop n",
    "  if lo ≥ hi then \"\" else (((s.drop lo.toNat).toString).take (hi - lo).toNat).toString",
    "",
    "def tsListSlice {α : Type} (xs : List α) (start : Int) (stop : Int) : List α :=",
    "  let n := (xs.length : Int)",
    "  let lo := if start < 0 then max (n + start) 0 else min start n",
    "  let hi := if stop < 0 then max (n + stop) 0 else min stop n",
    "  if lo ≥ hi then [] else (xs.drop lo.toNat).take (hi - lo).toNat",
    "",
    "def tsDiv (a b : Int) : Int :=",
    "  if 0 ≤ a ∧ 0 < b then a / b",
    "  else",
    "    let q : Int := ((a.natAbs / b.natAbs : Nat) : Int)",
    "    if a < 0 then (if b < 0 then q else -q) else (if b < 0 then -q else q)",
    "",
    "def tsRem (a b : Int) : Int := if 0 ≤ a ∧ 0 < b then a % b else a - b * tsDiv a b",
    "",
    "def tsFloorDiv (a b : Int) : Int := if b > 0 then a / b else Int.fdiv a b",
    "",
    "def tsCeilDiv (a b : Int) : Int := if b > 0 then -((-a) / b) else -Int.fdiv (-a) b",
    "",
    "def pyMod (a b : Int) : Int := if b > 0 then a % b else Int.fmod a b",
    "",
    "def pyListGet {α : Type} (xs : List α) (i : Int) : Option α :=",
    "  let idx := if i < 0 then (xs.length : Int) + i else i",
    "  if idx < 0 then none else xs[idx.toNat]?",
    "",
    "def pyStringGet (s : String) (i : Int) : Option String :=",
    "  let n : Int := (s.length : Int)",
    "  let idx := if i < 0 then n + i else i",
    "  if idx < 0 then none",
    "  else match s.toList[idx.toNat]? with",
    "    | some c => some (String.singleton c)",
    "    | none => none",
    "",
    "def tsListFindIndex {α : Type} (p : α → Bool) : List α → Int",
    "  | [] => -1",
    "  | x :: xs => if p x then 0 else let r := tsListFindIndex p xs; if r < 0 then -1 else r + 1",
    "",
    "def tsListGetD {α : Type} : List α → Int → α → α",
    "  | [], _, dflt => dflt",
    "  | x :: _, 0, _ => x",
    "  | _ :: xs, i, dflt => if i ≤ 0 then dflt else tsListGetD xs (i - 1) dflt",
    "",
    "def tsListFindD {α : Type} (p : α → Bool) : List α → α → α",
    "  | [], dflt => dflt",
    "  | x :: xs, dflt => if p x then x else tsListFindD p xs dflt",
    "",
    "def tsListGet {α : Type} (xs : List α) (i : Int) : Option α :=",
    "  if i < 0 then none else xs[i.toNat]?",
    "",
    "theorem tsListGet_nil {α : Type} (i : Int) : tsListGet ([] : List α) i = none := by",
    "  unfold tsListGet; split <;> simp",
    "",
    "theorem tsListGet_cons {α : Type} (a : α) (as : List α) (i : Int) :",
    "    tsListGet (a :: as) i = if i = 0 then some a else if i < 0 then none else tsListGet as (i - 1) := by",
    "  unfold tsListGet",
    "  by_cases h0 : i = 0",
    "  · subst h0; simp",
    "  · by_cases hneg : i < 0",
    "    · simp [h0, hneg]",
    "    · have hsub : ¬(i - 1 < 0) := by omega",
    "      have hnat : i.toNat = (i - 1).toNat + 1 := by omega",
    "      simp only [h0, hneg, hsub, ↓reduceIte]; rw [hnat]; rfl",
    "",
    "theorem tsFoldl_early_map_inv {α β γ σ : Type}",
    "    (inv : σ → Prop)",
    "    (step1 : Option β × σ → α → Option β × σ)",
    "    (step2 : Option γ × σ → α → Option γ × σ)",
    "    (post : γ → β)",
    "    (h_stop1 : ∀ r s x, step1 (some r, s) x = (some r, s))",
    "    (h_stop2 : ∀ r s x, step2 (some r, s) x = (some r, s))",
    "    (h_step : ∀ s x, inv s →",
    "      (∀ r, (step2 (none, s) x).1 = some r → (step1 (none, s) x).1 = some (post r)) ∧",
    "      ((step2 (none, s) x).1 = none → (step1 (none, s) x).1 = none ∧ (step1 (none, s) x).2 = (step2 (none, s) x).2 ∧ inv (step2 (none, s) x).2))",
    "    (xs : List α) :",
    "    ∀ (s : σ), inv s →",
    "      (List.foldl step1 (none, s) xs).1 =",
    "      ((List.foldl step2 (none, s) xs).1).map post := by",
    "  induction xs with",
    "  | nil => intro s _; rfl",
    "  | cons x xs ih =>",
    "    intro s hs",
    "    simp only [List.foldl_cons]",
    "    have ⟨h_some, h_none⟩ := h_step s x hs",
    "    cases h2 : (step2 (none, s) x).1 with",
    "    | none =>",
    "      have ⟨h1_none, h1_s, hs2⟩ := h_none h2",
    "      have h1_eq : step1 (none, s) x = (none, (step2 (none, s) x).2) := Prod.ext h1_none h1_s",
    "      have h2_eq : step2 (none, s) x = (none, (step2 (none, s) x).2) := Prod.ext h2 rfl",
    "      rw [h1_eq, h2_eq]",
    "      exact ih (step2 (none, s) x).2 hs2",
    "    | some r =>",
    "      have h_const1 : ∀ (ys : List α) (b : β) (st : σ),",
    "          (List.foldl step1 (some b, st) ys).1 = some b := by",
    "        intro ys; induction ys with",
    "        | nil => intro _ _; rfl",
    "        | cons _ _ ihy => intro b st; simp only [List.foldl_cons, h_stop1]; exact ihy b st",
    "      have h_const2 : ∀ (ys : List α) (c : γ) (st : σ),",
    "          (List.foldl step2 (some c, st) ys).1 = some c := by",
    "        intro ys; induction ys with",
    "        | nil => intro _ _; rfl",
    "        | cons _ _ ihy => intro c st; simp only [List.foldl_cons, h_stop2]; exact ihy c st",
    "      have h1_eq : step1 (none, s) x = (some (post r), (step1 (none, s) x).2) := Prod.ext (h_some r h2) rfl",
    "      have h2_eq : step2 (none, s) x = (some r, (step2 (none, s) x).2) := Prod.ext h2 rfl",
    "      rw [h1_eq, h2_eq, h_const1, h_const2]",
    "      rfl",
    "",
    "theorem tsFoldl_early_join_elim_inv {α β γ σ : Type}",
    "    (inv : σ → Prop)",
    "    (step1 : Option (Option β) × σ → α → Option (Option β) × σ)",
    "    (step2 : Option (Option γ) × σ → α → Option (Option γ) × σ)",
    "    (f : γ → Option β)",
    "    (h_stop1 : ∀ r s x, step1 (some r, s) x = (some r, s))",
    "    (h_stop2 : ∀ r s x, step2 (some r, s) x = (some r, s))",
    "    (h_step : ∀ s x, inv s →",
    "      (∀ r, (step2 (none, s) x).1 = some r → (step1 (none, s) x).1 = some (Option.elim r none f)) ∧",
    "      ((step2 (none, s) x).1 = none → (step1 (none, s) x).1 = none ∧ (step1 (none, s) x).2 = (step2 (none, s) x).2 ∧ inv (step2 (none, s) x).2))",
    "    (xs : List α) (s : σ) (hs : inv s) :",
    "    (Option.elim (List.foldl step1 (none, s) xs).1 none (fun r => r)) =",
    "    Option.elim (Option.elim (List.foldl step2 (none, s) xs).1 none (fun r => r)) none f := by",
    "  have hm := tsFoldl_early_map_inv inv step1 step2 (fun o => Option.elim o none f) h_stop1 h_stop2 h_step xs s hs",
    "  rw [hm]",
    "  cases (List.foldl step2 (none, s) xs).1 with",
    "  | none => rfl",
    "  | some v => rfl",
    "",
    "theorem tsListGetD_eq_getD_tsListGet {α : Type} :",
    "    ∀ (xs : List α) (i : Int) (dflt : α), tsListGetD xs i dflt = (tsListGet xs i).getD dflt",
    "  | [], i, dflt => by unfold tsListGetD tsListGet; split <;> rfl",
    "  | x :: xs, i, dflt => by",
    "    cases i with",
    "    | ofNat n =>",
    "      cases n with",
    "      | zero => rfl",
    "      | succ k =>",
    "        have hstep : tsListGetD (x :: xs) (Int.ofNat (k + 1)) dflt = tsListGetD xs (Int.ofNat k) dflt := by",
    "          change (if Int.ofNat (k + 1) ≤ 0 then dflt else tsListGetD xs (Int.ofNat (k + 1) - 1) dflt) = _",
    "          simp only [Int.ofNat_eq_natCast]",
    "          split",
    "          · omega",
    "          · congr 1; omega",
    "        rw [hstep, tsListGetD_eq_getD_tsListGet xs (Int.ofNat k) dflt]",
    "        simp only [tsListGet, Int.ofNat_eq_natCast, Int.toNat_natCast]",
    "        split",
    "        · omega",
    "        · split",
    "          · omega",
    "          · rfl",
    "    | negSucc n =>",
    "      have hstep : tsListGetD (x :: xs) (Int.negSucc n) dflt = dflt := by",
    "        change (if Int.negSucc n ≤ 0 then dflt else tsListGetD xs (Int.negSucc n - 1) dflt) = dflt",
    "        split",
    "        · rfl",
    "        · omega",
    "      rw [hstep]",
    "      simp only [tsListGet]",
    "      split",
    "      · rfl",
    "      · omega",
    "",
    "def tsListAt {α : Type} (xs : List α) (i : Int) : Option α :=",
    "  let n : Int := (xs.length : Int)",
    "  let idx := if i < 0 then n + i else i",
    "  if idx < 0 || idx ≥ n then none else xs[idx.toNat]?",
    "",
    "def tsRangeNat (start : Int) : Nat → List Int",
    "  | 0 => []",
    "  | n + 1 => start :: tsRangeNat (start + 1) n",
    "",
    "def tsRange (start stop : Int) : List Int :=",
    "  if stop > start then tsRangeNat start (stop - start).toNat else []",
    "",
    "def tsRangeDownNat (start : Int) : Nat → List Int",
    "  | 0 => []",
    "  | n + 1 => start :: tsRangeDownNat (start - 1) n",
    "",
    "def tsRangeDown (start stop : Int) : List Int :=",
    "  if start > stop then tsRangeDownNat start (start - stop).toNat else []",
    "",
    "inductive TsAsync (α : Type) where",
    "  | sync (v : α)",
    "  | ok (v : α)",
    "  | err (e : Int)",
    "deriving DecidableEq, Repr",
    "",
    "def tsIsPromise {α : Type} : TsAsync α → Bool",
    "  | .sync _ => false",
    "  | .ok _ => true",
    "  | .err _ => true",
    "",
    "def tsWrapPromise {α : Type} : TsAsync α → TsAsync α",
    "  | .sync v => .ok v",
    "  | .ok v => .ok v",
    "  | .err e => .err e",
    "",
    "def tsThen {α β : Type} (x : TsAsync α) (f : α → TsAsync β) : TsAsync β :=",
    "  match x with",
    "  | .sync v => tsWrapPromise (f v)",
    "  | .ok v => tsWrapPromise (f v)",
    "  | .err e => .err e",
    "",
    "def tsThenPure {α β : Type} (x : TsAsync α) (f : α → β) : TsAsync β :=",
    "  match x with",
    "  | .sync v => .ok (f v)",
    "  | .ok v => .ok (f v)",
    "  | .err e => .err e",
    "",
    "def tsCatch {α : Type} (x : TsAsync α) (f : Int → TsAsync α) : TsAsync α :=",
    "  match x with",
    "  | .sync v => .sync v",
    "  | .ok v => .ok v",
    "  | .err e => tsWrapPromise (f e)",
    "",
    "def tsPromiseAll {α : Type} : List (TsAsync α) → TsAsync (List α)",
    "  | [] => .ok []",
    "  | x :: xs =>",
    "    match x with",
    "    | .err e => .err e",
    "    | .sync v =>",
    "      match tsPromiseAll xs with",
    "      | .ok vs => .ok (v :: vs)",
    "      | .err e => .err e",
    "      | .sync vs => .ok (v :: vs)",
    "    | .ok v =>",
    "      match tsPromiseAll xs with",
    "      | .ok vs => .ok (v :: vs)",
    "      | .err e => .err e",
    "      | .sync vs => .ok (v :: vs)",
    "",
    "def tsPromiseAll2 {α β : Type} (a : TsAsync α) (b : TsAsync β) : TsAsync (α × β) :=",
    "  match a, b with",
    "  | .err e, _ => .err e",
    "  | _, .err e => .err e",
    "  | .sync va, .sync vb => .ok (va, vb)",
    "  | .sync va, .ok vb => .ok (va, vb)",
    "  | .ok va, .sync vb => .ok (va, vb)",
    "  | .ok va, .ok vb => .ok (va, vb)",
    "",
    "def tsUnwrapSyncList {α : Type} : List (TsAsync α) → List α",
    "  | [] => []",
    "  | .sync v :: xs => v :: tsUnwrapSyncList xs",
    "  | .ok v :: xs => v :: tsUnwrapSyncList xs",
    "  | .err _ :: xs => tsUnwrapSyncList xs",
    "",
    "def tsAnyPromise {α : Type} (xs : List (TsAsync α)) : Bool :=",
    "  xs.any tsIsPromise",
    "",
    "inductive TsErr where",
    "  | undef",
    "  | nullVal",
    "  | boolVal (b : Bool)",
    "  | intVal (n : Int)",
    "  | strVal (s : String)",
    "  | errObj (ctor : String) (name : String) (message : String)",
    "  | opaqueVal (id : Int) (truthy : Bool)",
    "deriving DecidableEq, Repr",
    "",
    "def tsErrTruthy : TsErr → Bool",
    "  | .undef => false",
    "  | .nullVal => false",
    "  | .boolVal b => b",
    "  | .intVal n => decide (n ≠ 0)",
    "  | .strVal s => decide (s ≠ \"\")",
    "  | .errObj _ _ _ => true",
    "  | .opaqueVal _ t => t",
    "",
    "inductive TsOutcome (σ ρ : Type) where",
    "  | fall (state : σ)",
    "  | ret (val : ρ)",
    "  | err (state : σ) (e : TsErr)",
    "deriving DecidableEq, Repr",
    "",
    "inductive TsNullish (α : Type) where",
    "  | val (v : α)",
    "  | nullVal",
    "  | undefVal",
    "deriving DecidableEq, Repr",
    "",
    "theorem tsFlatten_map_singleton {α β : Type} (f : α → β) (xs : List α) :",
    "    (List.map (fun x => [f x]) xs).flatten = List.map f xs := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih => simp [ih]",
    "",
    "theorem tsFlatten_singleton_id {α : Type} (xs : List α) :",
    "    (List.map (fun x => [x]) xs).flatten = xs := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih => simp [ih]",
    "",
    "theorem tsFoldl_filter {α β : Type} (p : α → Bool) (f : β → α → β) (acc : β) (xs : List α) :",
    "    List.foldl (fun a x => if p x then f a x else a) acc xs = List.foldl f acc (xs.filter p) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases h : p x <;> simp [ih]",
    "",
    "theorem tsFoldl_filter_neg {α β : Type} (p : α → Bool) (f : β → α → β) (acc : β) (xs : List α) :",
    "    List.foldl (fun a x => if (!p x) = true then a else f a x) acc xs = List.foldl f acc (xs.filter p) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases h : p x",
    "    · simp only [Bool.not_false, ↓reduceIte]; exact ih acc",
    "    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih (f acc x)",
    "",
    "theorem tsFoldl_append_id {α : Type} (acc : List α) (xs : List α) :",
    "    List.foldl (fun a x => a ++ [x]) acc xs = acc ++ xs := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons]",
    "    rw [ih, List.append_assoc, List.singleton_append]",
    "",
    "theorem tsFoldl_partition {α : Type} (p : α → Bool) (a b : List α) (xs : List α) :",
    "    List.foldl (fun (acc : List α × List α) x => if p x = true then (acc.1 ++ [x], acc.2) else (acc.1, acc.2 ++ [x])) (a, b) xs =",
    "      (a ++ xs.filter p, b ++ xs.filter (fun x => !p x)) := by",
    "  induction xs generalizing a b with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases h : p x <;> simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_partition_swap {α : Type} (p : α → Bool) (a b : List α) (xs : List α) :",
    "    List.foldl (fun (acc : List α × List α) x => if p x = true then (acc.1, acc.2 ++ [x]) else (acc.1 ++ [x], acc.2)) (a, b) xs =",
    "      (a ++ xs.filter (fun x => !p x), b ++ xs.filter p) := by",
    "  induction xs generalizing a b with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases h : p x <;> simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_filter_prop {α β : Type} (p : α → Prop) [DecidablePred p] (f : β → α → β) (acc : β) (xs : List α) :",
    "    List.foldl (fun a x => if p x then f a x else a) acc xs = List.foldl f acc (xs.filter (fun x => decide (p x))) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases h : p x <;> simp [h, ih]",
    "",
    "theorem tsFoldl_filter_neg_prop {α β : Type} (p : α → Prop) [DecidablePred p] (f : β → α → β) (acc : β) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a else f a x) acc xs = List.foldl f acc (xs.filter (fun x => decide (¬p x))) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases h : p x <;> simp [h, ih]",
    "",
    "theorem tsFoldl_append_filter {α : Type} (p : α → Bool) (acc : List α) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a ++ [x] else a) acc xs = acc ++ xs.filter p := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases h : p x <;> simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_filter_prop {α : Type} (p : α → Prop) [DecidablePred p] (acc : List α) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a ++ [x] else a) acc xs = acc ++ xs.filter (fun x => decide (p x)) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases h : p x <;> simp [h, ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_map {α β : Type} (f : α → β) (acc : List β) (xs : List α) :",
    "    List.foldl (fun a x => a ++ [f x]) acc xs = acc ++ xs.map f := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.map_cons]",
    "    simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_filter_map {α β : Type} (p : α → Bool) (f : α → β) (acc : List β) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a ++ [f x] else a) acc xs = acc ++ (xs.filter p).map f := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases h : p x <;> simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_filter_map_prop {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) (acc : List β) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a ++ [f x] else a) acc xs = acc ++ (xs.filter (fun x => decide (p x))).map f := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases h : p x <;> simp [h, ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_flatMap {α β : Type} (f : α → List β) (acc : List β) (xs : List α) :",
    "    List.foldl (fun a x => a ++ f x) acc xs = acc ++ xs.flatMap f := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.flatMap_cons]",
    "    simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_partition_map_prop {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) (a b : List β) (xs : List α) :",
    "    List.foldl (fun (acc : List β × List β) x => if p x then (acc.1 ++ [f x], acc.2) else (acc.1, acc.2 ++ [f x])) (a, b) xs =",
    "      (a ++ (xs.filter (fun x => decide (p x))).map f, b ++ (xs.filter (fun x => !decide (p x))).map f) := by",
    "  induction xs generalizing a b with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases h : p x <;> simp [h, ih, List.append_assoc]",
    "",
    "theorem tsListSlice_drop {α : Type} (xs : List α) (k : Int) (hk : 0 ≤ k) :",
    "    tsListSlice xs k (xs.length : Int) = xs.drop k.toNat := by",
    "  unfold tsListSlice",
    "  dsimp only",
    "  have h1 : ¬(k < 0) := by omega",
    "  have h2 : ¬((xs.length : Int) < 0) := by omega",
    "  have h3 : min (xs.length : Int) (xs.length : Int) = (xs.length : Int) := by omega",
    "  simp only [h1, h2, h3, ↓reduceIte]",
    "  by_cases hge : min k (xs.length : Int) ≥ (xs.length : Int)",
    "  · have hle : xs.length ≤ k.toNat := by omega",
    "    simp [hge, List.drop_eq_nil_of_le hle]",
    "  · have hmin : min k (xs.length : Int) = k := by omega",
    "    have hnotge : ¬(k ≥ (xs.length : Int)) := by omega",
    "    have hsub : ((xs.length : Int) - k).toNat = xs.length - k.toNat := by omega",
    "    simp only [hmin, hnotge, ↓reduceIte, hsub]",
    "    exact List.take_of_length_le (by simp)",
    "",
    "theorem tsListSlice_zero_one {α : Type} (x : α) (xs : List α) :",
    "    tsListSlice (x :: xs) 0 1 = [x] := by",
    "  simp only [tsListSlice, List.length_cons, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]",
    "  have h0 : min (0 : Int) ((xs.length : Int) + 1) = 0 := by omega",
    "  have h1 : min (1 : Int) ((xs.length : Int) + 1) = 1 := by omega",
    "  simp [h0, h1]",
    "",
    "theorem tsListSlice_one_end {α : Type} (x : α) (xs : List α) :",
    "    tsListSlice (x :: xs) 1 ((x :: xs).length : Int) = xs := by",
    "  cases xs with",
    "  | nil => simp [tsListSlice]",
    "  | cons y ys =>",
    "    simp only [tsListSlice, List.length_cons, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]",
    "    have hneg : ¬((((ys.length : Int) + 1) + 1) < 0) := by omega",
    "    have h0 : min (1 : Int) (((ys.length : Int) + 1) + 1) = 1 := by omega",
    "    have h1 : min (((ys.length : Int) + 1) + 1) (((ys.length : Int) + 1) + 1) = ((ys.length : Int) + 1) + 1 := by omega",
    "    have h2 : ¬((1 : Int) ≥ ((ys.length : Int) + 1) + 1) := by omega",
    "    have h3 : ((((ys.length : Int) + 1) + 1) - 1).toNat = ys.length + 1 := by omega",
    "    simp [hneg, h0, h1, h2, h3, List.take_succ_cons, List.take_length]",
    "",
    "theorem tsFoldl_partition_first_rest {α : Type} (p : α → Bool) (l m q xs : List α) :",
    "    List.foldl (fun (acc : List α × (List α × List α)) x =>",
    "      if p x = true then (acc.1 ++ [x], acc.2)",
    "      else if (acc.2.1.length : Int) < 1 then (acc.1, (acc.2.1 ++ [x], acc.2.2))",
    "      else (acc.1, (acc.2.1, acc.2.2 ++ [x]))) (l, (m, q)) xs =",
    "    (l ++ xs.filter p,",
    "      if m = [] then (tsListSlice (xs.filter (fun x => !p x)) 0 1, q ++ tsListSlice (xs.filter (fun x => !p x)) 1 ((xs.filter (fun x => !p x)).length : Int))",
    "      else (m, q ++ xs.filter (fun x => !p x))) := by",
    "  induction xs generalizing l m q with",
    "  | nil =>",
    "    cases m <;> simp [tsListSlice]",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases hp : p x",
    "    · cases m with",
    "      | nil =>",
    "        have h0 : (([] : List α).length : Int) < 1 := by simp",
    "        simp only [Bool.false_eq_true, ↓reduceIte, h0, List.nil_append, Bool.not_false]",
    "        rw [ih]",
    "        simp only [List.cons_ne_nil, ↓reduceIte, tsListSlice_zero_one, tsListSlice_one_end]",
    "      | cons y ys =>",
    "        have hlen : ¬((y :: ys).length : Int) < 1 := by simp; omega",
    "        simp only [Bool.false_eq_true, ↓reduceIte, hlen, Bool.not_false]",
    "        rw [ih]",
    "        simp [List.append_assoc]",
    "    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]",
    "      rw [ih]",
    "      simp [List.append_assoc]",
    "",
    "theorem tsOption_neq_none_eq_getD {α : Type} (o : Option α) (d : α) :",
    "    (if o ≠ none then o else some d) = some (Option.getD o d) := by",
    "  cases o <;> simp",
    "",
    "theorem tsOption_not_eq_none_eq_getD {α : Type} (o : Option α) (d : α) :",
    "    (if ¬o = none then o else some d) = some (Option.getD o d) := by",
    "  cases o <;> simp",
    "",
    "theorem tsOption_eq_none_eq_getD {α : Type} (o : Option α) (d : α) :",
    "    (if o = none then some d else o) = some (Option.getD o d) := by",
    "  cases o <;> simp",
    "",
    "theorem tsRangeNat_shift (k : Nat) (a : Int) :",
    "    List.map (fun i => a + i) (tsRangeNat 0 k) = tsRangeNat a k := by",
    "  induction k generalizing a with",
    "  | zero => rfl",
    "  | succ k ih =>",
    "    simp only [tsRangeNat, List.map_cons, Int.add_zero]",
    "    congr 1",
    "    rw [Int.zero_add, ← ih (a + 1), ← ih 1, List.map_map]",
    "    apply List.map_congr_left",
    "    intro x _",
    "    simp [Function.comp]",
    "    omega",
    "",
    "theorem tsRange_shift (s e : Int) :",
    "    List.map (fun i => s + i) (tsRange 0 (if s < e then e - s else 0)) = tsRange s e := by",
    "  unfold tsRange",
    "  by_cases h : s < e",
    "  · simp [h, tsRangeNat_shift]",
    "  · simp [h]",
    "",
    "theorem tsRange_map_add (s e : Int) :",
    "    List.map (fun k => s + k) (tsRange 0 (e - s)) = tsRange s e := by",
    "  unfold tsRange",
    "  by_cases h : e > s",
    "  · have : e - s > 0 := by omega",
    "    simp [h, this, tsRangeNat_shift]",
    "  · have : ¬(e - s > 0) := by omega",
    "    simp [h, this]",
    "",
    "theorem tsRangeDownNat_shift (k : Nat) (a : Int) :",
    "    List.map (fun i => a - i) (tsRangeNat 0 k) = tsRangeDownNat a k := by",
    "  induction k generalizing a with",
    "  | zero => rfl",
    "  | succ k ih =>",
    "    simp only [tsRangeNat, tsRangeDownNat, List.map_cons, Int.sub_zero]",
    "    congr 1",
    "    rw [Int.zero_add, ← ih (a - 1), ← tsRangeNat_shift k 1, List.map_map]",
    "    apply List.map_congr_left",
    "    intro x _",
    "    simp [Function.comp]",
    "    omega",
    "",
    "theorem tsRangeDown_map_sub (s e : Int) :",
    "    List.map (fun k => s - k) (tsRange 0 (s - e)) = tsRangeDown s e := by",
    "  unfold tsRange tsRangeDown",
    "  by_cases h : s > e",
    "  · have : s - e > 0 := by omega",
    "    simp [h, this, tsRangeDownNat_shift]",
    "  · have : ¬(s - e > 0) := by omega",
    "    simp [h, this]",
    "",
    "theorem tsFoldl_tsRange_shift {α : Type} (f : α → Int → α) (acc : α) (s e : Int) :",
    "    List.foldl f acc (tsRange s e) = List.foldl (fun a k => f a (s + k)) acc (tsRange 0 (e - s)) := by",
    "  rw [← tsRange_map_add s e, List.foldl_map]",
    "",
    "theorem tsFoldl_tsRangeDown_shift {α : Type} (f : α → Int → α) (acc : α) (s e : Int) :",
    "    List.foldl f acc (tsRangeDown s e) = List.foldl (fun a k => f a (s - k)) acc (tsRange 0 (s - e)) := by",
    "  rw [← tsRangeDown_map_sub s e, List.foldl_map]",
    "",
    "theorem tsFoldl_break_const {α β : Type} (f : Bool × β → α → Bool × β) (b : β) (xs : List α)",
    "    (h : ∀ st x, st.1 = true → f st x = st) :",
    "    List.foldl f (true, b) xs = (true, b) := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons]",
    "    rw [h (true, b) x rfl]",
    "    exact ih",
    "",
    "theorem tsFoldl_break_find {α : Type} (p : α → Bool) (d : α) (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × α) (x : α) => if acc.1 = true then acc else if p x = true then (true, x) else (false, acc.2)) (false, d) xs).2 =",
    "      Option.getD (xs.find? p) d := by",
    "  induction xs generalizing d with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.find?_cons]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, ↓reduceIte]",
    "      exact ih d",
    "    · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]",
    "      rw [tsFoldl_break_const _ _ _ (fun st _ h => by simp [h])]",
    "",
    "theorem tsFoldl_break_find_prop {α : Type} (p : α → Prop) [DecidablePred p] (d : α) (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × α) (x : α) => if acc.1 = true then acc else if p x then (true, x) else (false, acc.2)) (false, d) xs).2 =",
    "      Option.getD (xs.find? (fun x => decide (p x))) d := by",
    "  induction xs generalizing d with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.find?_cons]",
    "    by_cases hp : p x",
    "    · simp only [hp, decide_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some]",
    "      rw [tsFoldl_break_const _ _ _ (fun st _ h => by simp [h])]",
    "    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]",
    "      exact ih d",
    "",
    "theorem tsListFindIndex_ge_neg_one {α : Type} (p : α → Bool) (xs : List α) :",
    "    -1 ≤ tsListFindIndex p xs := by",
    "  induction xs with",
    "  | nil => simp [tsListFindIndex]",
    "  | cons x xs ih =>",
    "    simp only [tsListFindIndex]",
    "    cases p x <;> simp <;> split <;> omega",
    "",
    "theorem tsListFindIndex_zipIdx_getD {α β : Type} (p : α × Nat → Bool) (xs : List α) (d : α) (f : α → β) (fb : β) :",
    "    (if (decide (tsListFindIndex p (List.zipIdx xs) ≠ -1)) = true then f (tsListGetD xs (tsListFindIndex p (List.zipIdx xs)) d) else fb) =",
    "    Option.elim (List.find? p (List.zipIdx xs)) fb (fun x => f x.1) := by",
    "  have hgo : ∀ (k : Nat) (ys : List α),",
    "      (if (decide (tsListFindIndex p (List.zipIdx ys k) ≠ -1)) = true then f (tsListGetD ys (tsListFindIndex p (List.zipIdx ys k)) d) else fb) =",
    "      Option.elim (List.find? p (List.zipIdx ys k)) fb (fun x => f x.1) := by",
    "    intro k ys",
    "    induction ys generalizing k with",
    "    | nil => simp [tsListFindIndex]",
    "    | cons y ys ih =>",
    "      simp only [List.zipIdx_cons, tsListFindIndex, List.find?_cons]",
    "      cases hp : p (y, k)",
    "      · simp only [Bool.false_eq_true, ↓reduceIte]",
    "        have hge := tsListFindIndex_ge_neg_one p (List.zipIdx ys (k + 1))",
    "        by_cases hneg : tsListFindIndex p (List.zipIdx ys (k + 1)) < 0",
    "        · have heq : tsListFindIndex p (List.zipIdx ys (k + 1)) = -1 := by omega",
    "          have hih := ih (k + 1)",
    "          simp only [↓reduceIte, heq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at hih ⊢",
    "          exact hih",
    "        · have hih := ih (k + 1)",
    "          have hne1 : tsListFindIndex p (List.zipIdx ys (k + 1)) + 1 ≠ -1 := by omega",
    "          have hne0 : tsListFindIndex p (List.zipIdx ys (k + 1)) ≠ -1 := by omega",
    "          simp only [hneg, ↓reduceIte, decide_eq_true_eq] at hih ⊢",
    "          have hpos : ∃ m : Nat, tsListFindIndex p (List.zipIdx ys (k + 1)) = (m : Int) :=",
    "            ⟨(tsListFindIndex p (List.zipIdx ys (k + 1))).toNat, by omega⟩",
    "          rcases hpos with ⟨m, hm⟩",
    "          rw [hm] at hih hne1 hne0 ⊢",
    "          have hadd : (m : Int) + 1 = Int.ofNat (m + 1) := by",
    "            change Int.ofNat m + Int.ofNat 1 = Int.ofNat (m + 1); rfl",
    "          rw [hadd] at hne1 ⊢",
    "          simp only [hne1, hne0, ↓reduceIte, tsListGetD] at hih ⊢",
    "          have hle : ¬(Int.ofNat (m + 1) ≤ 0) := by change ¬((m + 1 : Nat) : Int) ≤ 0; omega",
    "          have hsub : Int.ofNat (m + 1) - 1 = (m : Int) := by",
    "            change ((m + 1 : Nat) : Int) - 1 = (m : Int); omega",
    "          simp only [hle, ↓reduceIte, hsub]",
    "          exact hih",
    "      · simp [tsListGetD]",
    "  exact hgo 0 xs",
    "",
    "theorem tsListFindIndex_zipIdx_getD_some {α : Type} (p : α × Nat → Bool) (xs : List α) (d : α) (fb : Option α) :",
    "    (if (decide (tsListFindIndex p (List.zipIdx xs) ≠ -1)) = true then some (tsListGetD xs (tsListFindIndex p (List.zipIdx xs)) d) else fb) =",
    "    Option.elim (List.find? p (List.zipIdx xs)) fb (fun x => some x.1) :=",
    "  tsListFindIndex_zipIdx_getD p xs d some fb",
    "",
    "theorem tsString_append_eq_iff (p s t : String) :",
    "    (p ++ s = t) ↔",
    "      (p.toList.length ≤ t.toList.length ∧",
    "       t.toList.take p.toList.length = p.toList ∧",
    "       s = String.ofList (t.toList.drop p.toList.length)) := by",
    "  constructor",
    "  · intro h",
    "    have hl : p.toList ++ s.toList = t.toList := by",
    "      simpa [String.toList_append] using congrArg String.toList h",
    "    refine ⟨?_, ?_, ?_⟩",
    "    · rw [← hl, List.length_append]; omega",
    "    · rw [← hl, List.take_left]",
    "    · rw [← hl, List.drop_left, String.ofList_toList]",
    "  · rintro ⟨_, htake, hs⟩",
    "    apply String.ext_iff.mpr",
    "    rw [String.toList_append, hs, String.toList_ofList]",
    "    have h : p.toList ++ List.drop p.toList.length t.toList =",
    "        List.take p.toList.length t.toList ++ List.drop p.toList.length t.toList := by",
    "      rw [htake]",
    "    rw [h, List.take_append_drop]",
    "",
    "theorem tsListFindIndex_zipIdx_getD_id {α : Type} (p : α × Nat → Bool) (xs : List α) (d : α) (fb : α) :",
    "    (if (decide (tsListFindIndex p (List.zipIdx xs) ≠ -1)) = true then tsListGetD xs (tsListFindIndex p (List.zipIdx xs)) d else fb) =",
    "    Option.elim (List.find? p (List.zipIdx xs)) fb (fun x => x.1) :=",
    "  tsListFindIndex_zipIdx_getD p xs d id fb",
    "",
    "theorem tsListFindIndex_zipIdx_getD_nullish {α : Type} (p : α × Nat → Bool) (xs : List α) (d : α) (fb : TsNullish α) :",
    "    (if (decide (tsListFindIndex p (List.zipIdx xs) ≠ -1)) = true then TsNullish.val (tsListGetD xs (tsListFindIndex p (List.zipIdx xs)) d) else fb) =",
    "    Option.elim (List.find? p (List.zipIdx xs)) fb (fun x => TsNullish.val x.1) :=",
    "  tsListFindIndex_zipIdx_getD p xs d TsNullish.val fb",
    "",
    "theorem tsListFindIndex_ge_zero_iff {α : Type} (p : α → Bool) (xs : List α) :",
    "    decide (tsListFindIndex p xs ≥ 0) = xs.any p := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [tsListFindIndex, List.any_cons]",
    "    cases h : p x",
    "    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]",
    "      by_cases hr : tsListFindIndex p xs < 0",
    "      · have hge : ¬(tsListFindIndex p xs ≥ 0) := by omega",
    "        simp [hr, hge] at ih ⊢; exact ih",
    "      · have hge : tsListFindIndex p xs ≥ 0 := by omega",
    "        have hge1 : tsListFindIndex p xs + 1 ≥ 0 := by omega",
    "        simp [hr, hge, hge1] at ih ⊢; exact ih",
    "    · simp",
    "",
    "theorem tsListFindIndex_ge_zero_prop {α : Type} (p : α → Bool) (xs : List α) :",
    "    (0 ≤ tsListFindIndex p xs) ↔ (xs.any p = true) := by",
    "  rw [← tsListFindIndex_ge_zero_iff p xs]",
    "  simp [ge_iff_le]",
    "",
    "theorem tsOption_orElse_none {α : Type} (o : Option α) :",
    "    Option.orElse o (fun _ => none) = o := by cases o <;> rfl",
    "",
    "theorem tsOption_map_eq_match {α β : Type} (f : α → β) (o : Option α) :",
    "    Option.map f o = match o with | none => none | some x => some (f x) := by",
    "  cases o <;> rfl",
    "",
    "theorem tsOption_map_eq_elim {α β : Type} (f : α → β) (o : Option α) :",
    "    Option.map f o = Option.elim o none (fun x => some (f x)) := by",
    "  cases o <;> rfl",
    "",
    "theorem tsOption_elim_eq_match {α β : Type} (o : Option α) (n : β) (s : α → β) :",
    "    Option.elim o n s = match o with | none => n | some x => s x := by",
    "  cases o <;> rfl",
    "",
    "theorem tsListFind?_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :",
    "    List.find? p (x :: xs) = if p x = true then some x else List.find? p xs := by",
    "  simp only [List.find?]",
    "  cases p x <;> rfl",
    "",
    "theorem tsOption_map_ite {α β : Type} (c : Prop) [Decidable c] (f : α → β) (a b : Option α) :",
    "    Option.map f (if c then a else b) = if c then Option.map f a else Option.map f b := by",
    "  by_cases hc : c <;> simp [hc]",
    "",
    "theorem tsOption_bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : Option α) (f : α → Option β) :",
    "    Option.bind (if c then a else b) f = if c then Option.bind a f else Option.bind b f := by",
    "  by_cases hc : c <;> simp [hc]",
    "",
    "theorem tsOption_getD_ite {α : Type} (c : Prop) [Decidable c] (a b : Option α) (d : α) :",
    "    Option.getD (if c then a else b) d = if c then Option.getD a d else Option.getD b d := by",
    "  by_cases hc : c <;> simp [hc]",
    "",
    "theorem tsOption_elim_ite {α β : Type} (c : Prop) [Decidable c] (a b : Option α) (n : β) (s : α → β) :",
    "    Option.elim (if c then a else b) n s =",
    "    if c then Option.elim a n s else Option.elim b n s := by",
    "  by_cases hc : c <;> simp [hc]",
    "",
    "theorem tsOption_or_ite {α : Type} (c : Prop) [Decidable c] (a b d : Option α) :",
    "    Option.or (if c then a else b) d = if c then Option.or a d else Option.or b d := by",
    "  by_cases hc : c <;> simp [hc]",
    "",
    "theorem tsOption_or_some {α : Type} (v : α) (b : Option α) : Option.or (some v) b = some v := rfl",
    "",
    "theorem tsOption_or_none {α : Type} (b : Option α) : Option.or none b = b := rfl",
    "",
    "theorem tsFoldl_isSome_cons {α β : Type} (f : Option β → α → Option β) (x : α) (xs : List α) :",
    "    List.foldl (fun (acc : Option β) (y : α) => if acc.isSome then acc else f acc y) none (x :: xs) =",
    "    Option.or (f none x) (List.foldl (fun (acc : Option β) (y : α) => if acc.isSome then acc else f acc y) none xs) := by",
    "  simp only [List.foldl_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]",
    "  cases hx : f none x with",
    "  | none => rfl",
    "  | some v =>",
    "    simp only [Option.or]",
    "    induction xs with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "",
    "theorem tsFoldl_match_cons {α β : Type} (f : Option β → α → Option β) (x : α) (xs : List α) :",
    "    List.foldl (fun (acc : Option β) (y : α) => match acc with | some _ => acc | none => f acc y) none (x :: xs) =",
    "    Option.or (f none x) (List.foldl (fun (acc : Option β) (y : α) => match acc with | some _ => acc | none => f acc y) none xs) := by",
    "  simp only [List.foldl_cons]",
    "  cases hx : f none x with",
    "  | none => rfl",
    "  | some v =>",
    "    simp only [Option.or]",
    "    induction xs with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "",
    "theorem tsIte_or {α : Type} (p q : Prop) [Decidable p] [Decidable q] (t e : α) :",
    "    (if p ∨ q then t else e) = (if p then t else if q then t else e) := by",
    "  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]",
    "",
    "theorem tsListFindIndex_lt_zero_iff {α : Type} (p : α → Bool) (xs : List α) :",
    "    decide (tsListFindIndex p xs < 0) = !(xs.any p) := by",
    "  have h := tsListFindIndex_ge_zero_iff p xs",
    "  by_cases hlt : tsListFindIndex p xs < 0",
    "  · have hge : ¬(tsListFindIndex p xs ≥ 0) := by omega",
    "    simp only [hlt, hge, decide_true, decide_false] at h ⊢",
    "    rw [← h]; rfl",
    "  · have hge : tsListFindIndex p xs ≥ 0 := by omega",
    "    simp only [hlt, hge, decide_true, decide_false] at h ⊢",
    "    rw [← h]; rfl",
    "",
    "theorem tsListFindIndex_lt_zero_prop {α : Type} (p : α → Bool) (xs : List α) :",
    "    (tsListFindIndex p xs < 0) ↔ (xs.any p = false) := by",
    "  rw [← tsListFindIndex_ge_zero_iff p xs]",
    "  by_cases h : tsListFindIndex p xs < 0",
    "  · have hge : ¬(tsListFindIndex p xs ≥ 0) := by omega",
    "    simp [h, hge]",
    "  · have hge : tsListFindIndex p xs ≥ 0 := by omega",
    "    simp [h, hge]",
    "",
    "theorem tsFoldl_early_orElse {α β : Type} (f : α → Option β) (acc : Option β) (xs : List α) :",
    "    List.foldl (fun a x => match a with | some r => some r | none => f x) acc xs =",
    "    List.foldl (fun a x => Option.orElse a (fun _ => f x)) acc xs := by",
    "  induction xs generalizing acc with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    cases acc with",
    "    | none => simp [Option.orElse, ih]",
    "    | some r => simp [Option.orElse, ih]",
    "",
    "theorem tsBool_ite_false (c b : Bool) : (if c = true then false else b) = (!c && b) := by cases c <;> rfl",
    "",
    "theorem tsBool_ite_not_false (c b : Bool) : (if (!c) = true then false else b) = (c && b) := by cases c <;> rfl",
    "",
    "theorem tsBool_ite_true (c b : Bool) : (if c = true then true else b) = (c || b) := by cases c <;> rfl",
    "",
    "theorem tsBool_and_congr {a b c d : Bool} (h1 : a = c) (h2 : b = d) : (a && b) = (c && d) := by rw [h1, h2]",
    "",
    "theorem tsBool_or_congr {a b c d : Bool} (h1 : a = c) (h2 : b = d) : (a || b) = (c || d) := by rw [h1, h2]",
    "",
    "theorem tsFoldl_early_false_aux {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if !p x then some false else acc) (some false) xs with",
    "     | some r => r",
    "     | none => true) = false := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih => exact ih",
    "",
    "theorem tsFoldl_early_false_all {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if !p x then some false else acc) none xs with",
    "     | some r => r",
    "     | none => true) = xs.all p := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    cases hp : p x",
    "    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]",
    "      exact tsFoldl_early_false_aux p xs",
    "    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]",
    "      exact ih",
    "",
    "theorem tsFoldl_early_false_all_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if !p (f x) then some false else acc) none xs with",
    "     | some r => r",
    "     | none => true) = (xs.map f).all p := by",
    "  rw [← tsFoldl_early_false_all p (xs.map f)]",
    "  simp only [List.foldl_map]",
    "",
    "theorem tsFoldl_early_true_aux {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p x then some true else acc) (some true) xs with",
    "     | some r => r",
    "     | none => false) = true := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih => exact ih",
    "",
    "theorem tsFoldl_early_true_any {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p x then some true else acc) none xs with",
    "     | some r => r",
    "     | none => false) = xs.any p := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]",
    "      exact ih",
    "    · simp only [↓reduceIte, Bool.true_or]",
    "      exact tsFoldl_early_true_aux p xs",
    "",
    "theorem tsFoldl_early_true_any_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p (f x) then some true else acc) none xs with",
    "     | some r => r",
    "     | none => false) = (xs.map f).any p := by",
    "  rw [← tsFoldl_early_true_any p (xs.map f)]",
    "  simp only [List.foldl_map]",
    "",
    "def tsDedup {α : Type} [DecidableEq α] : List α → List α",
    "  | [] => []",
    "  | x :: xs => if x ∈ xs then tsDedup xs else x :: tsDedup xs",
    "",
    "def tsSetSize {α : Type} [DecidableEq α] (xs : List α) : Int :=",
    "  ((tsDedup xs).length : Int)",
    "",
    "def tsMapGetRev {α β : Type} [DecidableEq α] : List (α × β) → α → Option β",
    "  | [], _ => none",
    "  | (k', v) :: rest, k => if k' = k then some v else tsMapGetRev rest k",
    "",
    "def tsMapGet {α β : Type} [DecidableEq α] (m : List (α × β)) (k : α) : Option β :=",
    "  tsMapGetRev m.reverse k",
    "",
    "def tsMapHas {α β : Type} [DecidableEq α] (m : List (α × β)) (k : α) : Bool :=",
    "  m.any (fun p => decide (p.1 = k))",
    "",
    "def tsMapSize {α β : Type} [DecidableEq α] (m : List (α × β)) : Int :=",
    "  ((tsDedup (m.map Prod.fst)).length : Int)",
    "",
    "theorem tsFoldl_early_true_any_none {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p x = true then some true else none) none xs with",
    "     | some r => r",
    "     | none => false) = xs.any p := by",
    "  have hconst : ∀ (ys : List α),",
    "      (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "        match acc with",
    "        | some _ => acc",
    "        | none => if p x = true then some true else none) (some true) ys with",
    "       | some r => r",
    "       | none => false) = true := by",
    "    intro ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]; exact ih",
    "    · simp only [↓reduceIte, Bool.true_or]; exact hconst xs",
    "",
    "theorem tsFoldl_early_false_all_none {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if (!p x) = true then some false else none) none xs with",
    "     | some r => r",
    "     | none => true) = xs.all p := by",
    "  have hconst : ∀ (ys : List α),",
    "      (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "        match acc with",
    "        | some _ => acc",
    "        | none => if (!p x) = true then some false else none) (some false) ys with",
    "       | some r => r",
    "       | none => true) = false := by",
    "    intro ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    cases hp : p x",
    "    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]; exact hconst xs",
    "    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact ih",
    "",
    "theorem tsFoldl_early_true_any_prop {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p x then some true else none) none xs with",
    "     | some r => r",
    "     | none => false) = xs.any (fun x => decide (p x)) := by",
    "  have hconst : ∀ (ys : List α),",
    "      (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "        match acc with",
    "        | some _ => acc",
    "        | none => if p x then some true else none) (some true) ys with",
    "       | some r => r",
    "       | none => false) = true := by",
    "    intro ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    by_cases hp : p x",
    "    · simp only [hp, decide_true, ↓reduceIte, Bool.true_or]",
    "      exact hconst xs",
    "    · simp only [hp, decide_false, ↓reduceIte, Bool.false_or]",
    "      exact ih",
    "",
    "theorem tsFoldl_early_false_all_prop {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if ¬p x then some false else none) none xs with",
    "     | some r => r",
    "     | none => true) = xs.all (fun x => decide (p x)) := by",
    "  have hconst : ∀ (ys : List α),",
    "      (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "        match acc with",
    "        | some _ => acc",
    "        | none => if ¬p x then some false else none) (some false) ys with",
    "       | some r => r",
    "       | none => true) = false := by",
    "    intro ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    by_cases hp : p x",
    "    · simp only [hp, not_true_eq_false, decide_true, ↓reduceIte, Bool.true_and]",
    "      exact ih",
    "    · simp only [hp, not_false_eq_true, decide_false, ↓reduceIte, Bool.false_and]",
    "      exact hconst xs",
    "",
    "theorem tsFoldl_early_false_all_not {α : Type} (p : α → Bool) (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p x = true then some false else none) none xs with",
    "     | some r => r",
    "     | none => true) = xs.all (fun x => !p x) := by",
    "  have hconst : ∀ (ys : List α),",
    "      (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "        match acc with",
    "        | some _ => acc",
    "        | none => if p x = true then some false else none) (some false) ys with",
    "       | some r => r",
    "       | none => true) = false := by",
    "    intro ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Bool.true_and]",
    "      exact ih",
    "    · simp only [Bool.not_true, ↓reduceIte, Bool.false_and]",
    "      exact hconst xs",
    "",
    "theorem tsFoldl_early_false_all_not_prop {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :",
    "    (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if p x then some false else none) none xs with",
    "     | some r => r",
    "     | none => true) = xs.all (fun x => !decide (p x)) := by",
    "  have hconst : ∀ (ys : List α),",
    "      (match List.foldl (fun (acc : Option Bool) (x : α) =>",
    "        match acc with",
    "        | some _ => acc",
    "        | none => if p x then some false else none) (some false) ys with",
    "       | some r => r",
    "       | none => true) = false := by",
    "    intro ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    by_cases hp : p x",
    "    · simp only [hp, decide_true, Bool.not_true, ↓reduceIte, Bool.false_and]",
    "      exact hconst xs",
    "    · simp only [hp, decide_false, Bool.not_false, ↓reduceIte, Bool.true_and]",
    "      exact ih",
    "",
    "theorem tsFoldl_early_find {α : Type} (p : α → Bool) (xs : List α) :",
    "    List.foldl (fun (acc : Option α) (x : α) =>",
    "      if acc.isSome = true then acc else if p x = true then some x else none) none xs = xs.find? p := by",
    "  have hconst : ∀ (r : α) (ys : List α),",
    "      List.foldl (fun (acc : Option α) (x : α) =>",
    "        if acc.isSome = true then acc else if p x = true then some x else none) (some r) ys = some r := by",
    "    intro r ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => simp only [List.foldl_cons, Option.isSome_some, ↓reduceIte]; exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.find?_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih",
    "    · simp only [↓reduceIte]; exact hconst x xs",
    "",
    "theorem tsFoldl_early_find_prop {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :",
    "    List.foldl (fun (acc : Option α) (x : α) =>",
    "      if acc.isSome = true then acc else if p x then some x else none) none xs = xs.find? (fun x => decide (p x)) := by",
    "  have hconst : ∀ (r : α) (ys : List α),",
    "      List.foldl (fun (acc : Option α) (x : α) =>",
    "        if acc.isSome = true then acc else if p x then some x else none) (some r) ys = some r := by",
    "    intro r ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => simp only [List.foldl_cons, Option.isSome_some, ↓reduceIte]; exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.find?_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]",
    "    by_cases hp : p x",
    "    · simp only [hp, decide_true, ↓reduceIte]; exact hconst x xs",
    "    · simp only [hp, decide_false, ↓reduceIte]; exact ih",
    "",
    "theorem tsFoldl_or_any {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => p x || a) init xs = (init || xs.any p) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_or_any_r {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => a || p x) init xs = (init || xs.any p) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_and_all {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => p x && a) init xs = (init && xs.all p) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_and_all_r {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => a && p x) init xs = (init && xs.all p) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_any_bool {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => if p x = true then true else a) init xs = (init || xs.any p) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_any_prop {α : Type} (p : α → Prop) [DecidablePred p] (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => if p x then true else a) init xs = (init || xs.any (fun x => decide (p x))) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons]",
    "    rw [ih]; by_cases hp : p x <;> cases init <;> simp [hp]",
    "",
    "theorem tsFoldl_all_bool {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => if (!p x) = true then false else a) init xs = (init && xs.all p) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_all_not_bool {α : Type} (p : α → Bool) (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => if p x = true then false else a) init xs = (init && xs.all (fun x => !p x)) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    rw [ih]; cases p x <;> cases init <;> rfl",
    "",
    "theorem tsFoldl_all_not_prop {α : Type} (p : α → Prop) [DecidablePred p] (init : Bool) (xs : List α) :",
    "    List.foldl (fun (a : Bool) (x : α) => if ¬p x then false else a) init xs = (init && xs.all (fun x => decide (p x))) := by",
    "  induction xs generalizing init with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons]",
    "    rw [ih]; by_cases hp : p x <;> cases init <;> simp [hp]",
    "",
    "theorem tsFoldl_break_any {α : Type} (p : α → Bool) (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "      if acc.1 = true then acc else if p x = true then (true, true) else (false, acc.2)) (false, false) xs).2 =",
    "      xs.any p := by",
    "  have hconst : ∀ (b : Bool) (ys : List α),",
    "      (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "        if acc.1 = true then acc else if p x = true then (true, true) else (false, acc.2)) (true, b) ys).2 = b := by",
    "    intro b ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons, Bool.false_eq_true, ↓reduceIte]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]; exact ih",
    "    · simp only [↓reduceIte, Bool.true_or]; exact hconst true xs",
    "",
    "theorem tsFoldl_break_any_prop {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "      if acc.1 = true then acc else if p x then (true, true) else (false, acc.2)) (false, false) xs).2 =",
    "      xs.any (fun x => decide (p x)) := by",
    "  have hconst : ∀ (b : Bool) (ys : List α),",
    "      (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "        if acc.1 = true then acc else if p x then (true, true) else (false, acc.2)) (true, b) ys).2 = b := by",
    "    intro b ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.any_cons, Bool.false_eq_true, ↓reduceIte]",
    "    by_cases hp : p x",
    "    · simp only [hp, decide_true, ↓reduceIte, Bool.true_or]; exact hconst true xs",
    "    · simp only [hp, decide_false, ↓reduceIte, Bool.false_or]; exact ih",
    "",
    "theorem tsFoldl_break_all {α : Type} (p : α → Bool) (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "      if acc.1 = true then acc else if (!p x) = true then (true, false) else (false, acc.2)) (false, true) xs).2 =",
    "      xs.all p := by",
    "  have hconst : ∀ (b : Bool) (ys : List α),",
    "      (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "        if acc.1 = true then acc else if (!p x) = true then (true, false) else (false, acc.2)) (true, b) ys).2 = b := by",
    "    intro b ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons, Bool.false_eq_true, ↓reduceIte]",
    "    cases hp : p x",
    "    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]; exact hconst false xs",
    "    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact ih",
    "",
    "theorem tsFoldl_break_all_not {α : Type} (p : α → Bool) (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "      if acc.1 = true then acc else if p x = true then (true, false) else (false, acc.2)) (false, true) xs).2 =",
    "      xs.all (fun x => !p x) := by",
    "  have hconst : ∀ (b : Bool) (ys : List α),",
    "      (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "        if acc.1 = true then acc else if p x = true then (true, false) else (false, acc.2)) (true, b) ys).2 = b := by",
    "    intro b ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons, Bool.false_eq_true, ↓reduceIte]",
    "    cases hp : p x",
    "    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Bool.true_and]; exact ih",
    "    · simp only [Bool.not_true, ↓reduceIte, Bool.false_and]; exact hconst false xs",
    "",
    "theorem tsFoldl_break_all_prop {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :",
    "    (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "      if acc.1 = true then acc else if ¬p x then (true, false) else (false, acc.2)) (false, true) xs).2 =",
    "      xs.all (fun x => decide (p x)) := by",
    "  have hconst : ∀ (b : Bool) (ys : List α),",
    "      (List.foldl (fun (acc : Bool × Bool) (x : α) =>",
    "        if acc.1 = true then acc else if ¬p x then (true, false) else (false, acc.2)) (true, b) ys).2 = b := by",
    "    intro b ys; induction ys with",
    "    | nil => rfl",
    "    | cons _ _ ih => exact ih",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.all_cons, Bool.false_eq_true, ↓reduceIte]",
    "    by_cases hp : p x",
    "    · simp only [hp, not_true_eq_false, decide_true, ↓reduceIte, Bool.true_and]; exact ih",
    "    · simp only [hp, not_false_eq_true, decide_false, ↓reduceIte, Bool.false_and]; exact hconst false xs",
    "",
    "theorem tsFoldl_append_filter_neg {α : Type} (p : α → Bool) (acc : List α) (xs : List α) :",
    "    List.foldl (fun a x => if p x = true then a else a ++ [x]) acc xs = acc ++ xs.filter (fun x => !p x) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases hp : p x <;> simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_filter_neg_prop {α : Type} (p : α → Prop) [DecidablePred p] (acc : List α) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a else a ++ [x]) acc xs = acc ++ xs.filter (fun x => !decide (p x)) := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases hp : p x <;> simp [hp, ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_filter_neg_map {α β : Type} (p : α → Bool) (f : α → β) (acc : List β) (xs : List α) :",
    "    List.foldl (fun a x => if p x = true then a else a ++ [f x]) acc xs = acc ++ (xs.filter (fun x => !p x)).map f := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    cases hp : p x <;> simp [ih, List.append_assoc]",
    "",
    "theorem tsFoldl_append_filter_neg_map_prop {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) (acc : List β) (xs : List α) :",
    "    List.foldl (fun a x => if p x then a else a ++ [f x]) acc xs = acc ++ (xs.filter (fun x => !decide (p x))).map f := by",
    "  induction xs generalizing acc with",
    "  | nil => simp",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons, List.filter_cons]",
    "    by_cases hp : p x <;> simp [hp, ih, List.append_assoc]",
    "",
    "theorem tsList_filter_filter {α : Type} (p q : α → Bool) (xs : List α) :",
    "    (xs.filter p).filter q = xs.filter (fun x => p x && q x) := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]",
    "",
    "theorem tsList_any_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :",
    "    (xs.map f).any p = xs.any (fun x => p (f x)) := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih => simp [ih]",
    "",
    "theorem tsList_all_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :",
    "    (xs.map f).all p = xs.all (fun x => p (f x)) := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih => simp [ih]",
    "",
    "theorem tsList_any_filter {α : Type} (p q : α → Bool) (xs : List α) :",
    "    (xs.filter p).any q = xs.any (fun x => p x && q x) := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.filter_cons, List.any_cons]",
    "    cases hp : p x <;> simp [ih]",
    "",
    "theorem tsList_all_filter {α : Type} (p q : α → Bool) (xs : List α) :",
    "    (xs.filter p).all q = xs.all (fun x => !p x || q x) := by",
    "  induction xs with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.filter_cons, List.all_cons]",
    "    cases hp : p x <;> simp [ih]",
    "",
    "theorem tsRangeNat_eq_map_zipIdx {α : Type} (xs : List α) :",
    "    ∀ (k : Nat), tsRangeNat (k : Int) xs.length = (List.zipIdx xs k).map (fun p => (p.2 : Int)) := by",
    "  induction xs with",
    "  | nil => intro k; rfl",
    "  | cons x xs ih =>",
    "    intro k",
    "    simp only [List.length_cons, tsRangeNat, List.zipIdx_cons, List.map_cons]",
    "    congr 1",
    "    have hcast : ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by omega",
    "    rw [hcast]",
    "    exact ih (k + 1)",
    "",
    "theorem tsRange_eq_map_zipIdx {α : Type} (xs : List α) :",
    "    tsRange 0 (xs.length : Int) = (List.zipIdx xs).map (fun p => (p.2 : Int)) := by",
    "  unfold tsRange",
    "  cases xs with",
    "  | nil => simp",
    "  | cons x xs =>",
    "    have hpos : ((x :: xs).length : Int) > 0 := by simp",
    "    have htoNat : (((x :: xs).length : Int) - 0).toNat = (x :: xs).length := by simp",
    "    simp only [hpos, ↓reduceIte, htoNat]",
    "    exact tsRangeNat_eq_map_zipIdx (x :: xs) 0",
    "",
    "theorem tsListGet_of_mem_zipIdx {α : Type} {xs : List α} {p : α × Nat}",
    "    (h : p ∈ List.zipIdx xs) : tsListGet xs (p.2 : Int) = some p.1 := by",
    "  unfold tsListGet",
    "  have hnn : ¬((p.2 : Int) < 0) := by omega",
    "  have hnat : (p.2 : Int).toNat = p.2 := by omega",
    "  simp only [hnn, ↓reduceIte, hnat]",
    "  have hgo : ∀ (ys : List α) (k : Nat) (q : α × Nat), q ∈ List.zipIdx ys k → k ≤ q.2 ∧ ys[q.2 - k]? = some q.1 := by",
    "    intro ys; induction ys with",
    "    | nil => intro k q hq; cases hq",
    "    | cons y ys ih =>",
    "      intro k q hq",
    "      simp only [List.zipIdx_cons, List.mem_cons] at hq",
    "      rcases hq with rfl | htail",
    "      · simp",
    "      · have ⟨hle, hget⟩ := ih (k + 1) q htail",
    "        refine ⟨by omega, ?_⟩",
    "        have hsub : q.2 - k = (q.2 - (k + 1)) + 1 := by omega",
    "        rw [hsub, List.getElem?_cons_succ]",
    "        exact hget",
    "  have ⟨_, hget⟩ := hgo xs 0 p h",
    "  simpa using hget",
    "",
    "theorem tsListGetD_of_mem_zipIdx {α : Type} {xs : List α} {p : α × Nat} {d : α}",
    "    (h : p ∈ List.zipIdx xs) : tsListGetD xs (p.2 : Int) d = p.1 := by",
    "  rw [tsListGetD_eq_getD_tsListGet, tsListGet_of_mem_zipIdx h]",
    "  rfl",
    "",
    "theorem tsNot_decide (p : Prop) [Decidable p] : (!decide p) = decide (¬p) := by",
    "  by_cases hp : p <;> simp [hp]",
    "",
    "theorem tsList_map_congr {α β : Type} {xs : List α} {f1 f2 : α → β}",
    "    (h : ∀ x, x ∈ xs → f1 x = f2 x) :",
    "    xs.map f1 = xs.map f2 :=",
    "  List.map_congr_left h",
    "",
    "theorem tsList_foldl_congr {α β : Type} {xs : List α} {f1 f2 : β → α → β} (init : β)",
    "    (h : ∀ a x, x ∈ xs → f1 a x = f2 a x) :",
    "    List.foldl f1 init xs = List.foldl f2 init xs := by",
    "  induction xs generalizing init with",
    "  | nil => rfl",
    "  | cons x xs ih =>",
    "    simp only [List.foldl_cons]",
    "    rw [h init x (List.mem_cons_self ..)]",
    "    exact ih _ (fun a y hy => h a y (List.mem_cons_of_mem _ hy))",
    "",
    "theorem tsStringCharCodeAt_singleton (c : Char) :",
    "    tsStringCharCodeAt (String.singleton c) 0 = some (c.toNat : Int) := by",
    "  simp [tsStringCharCodeAt]",
    "",
    "theorem tsRangeNat_map_charCodeAt (chars : List Char) :",
    "    ∀ (start : Nat) (k : Nat),",
    "      k = chars.length - start →",
    "      (tsRangeNat (start : Int) k).map (fun i => if i < 0 then none else match chars[i.toNat]? with | some c => some (c.toNat : Int) | none => none) =",
    "      (chars.drop start).map (fun c => some (c.toNat : Int)) := by",
    "  intro start k hk",
    "  induction k generalizing start with",
    "  | zero =>",
    "    have hge : chars.length ≤ start := by omega",
    "    simp [tsRangeNat, List.drop_eq_nil_of_le hge]",
    "  | succ k ih =>",
    "    have hlt : start < chars.length := by omega",
    "    simp only [tsRangeNat, List.map_cons]",
    "    have hnonneg : ¬((start : Int) < 0) := by omega",
    "    have htoNat : (start : Int).toNat = start := by omega",
    "    have hget : chars[start]? = some chars[start] := List.getElem?_eq_getElem hlt",
    "    have hdrop : chars.drop start = chars[start] :: chars.drop (start + 1) := List.drop_eq_getElem_cons hlt",
    "    simp only [hnonneg, ↓reduceIte, htoNat, hget, hdrop, List.map_cons]",
    "    congr 1",
    "    have hcast : ((start : Int) + 1) = ((start + 1 : Nat) : Int) := by omega",
    "    rw [hcast]",
    "    exact ih (start + 1) (by omega)",
    "",
    "theorem tsRange_map_charCodeAt (s : String) (start : Int) (h0 : 0 ≤ start) :",
    "    (tsRange start (s.length : Int)).map (fun i => tsStringCharCodeAt s i) =",
    "    (tsStringSplit (tsSlice s start (s.length : Int)) \"\").map (fun c => tsStringCharCodeAt c 0) := by",
    "  have hlen : s.toList.length = s.length := String.length_toList",
    "  have hs0 : start = (start.toNat : Int) := by omega",
    "  have hslice_list : (tsSlice s start (s.length : Int)).toList = s.toList.drop start.toNat := by",
    "    unfold tsSlice",
    "    dsimp only",
    "    have hnonneg : ¬(start < 0) := by omega",
    "    have hnn : ¬((s.length : Int) < 0) := by omega",
    "    have hmin_n : min (s.length : Int) (s.length : Int) = (s.length : Int) := by omega",
    "    simp only [hnonneg, hnn, ↓reduceIte, hmin_n]",
    "    by_cases hge : min start (s.length : Int) ≥ (s.length : Int)",
    "    · have hle : s.toList.length ≤ start.toNat := by omega",
    "      simp [hge, List.drop_eq_nil_of_le hle]",
    "    · have hmin : min start (s.length : Int) = start := by omega",
    "      have hnotle : ¬((s.length : Int) ≤ start) := by omega",
    "      have hsub : ((s.length : Int) - start).toNat = s.toList.length - start.toNat := by omega",
    "      simp only [hmin, ge_iff_le, hnotle, ↓reduceIte, hsub]",
    "      simp [String.toList_copy_drop, String.toList_copy_take, List.take_of_length_le]",
    "  simp only [tsStringSplit, ↓reduceIte, List.map_map, Function.comp_def, tsStringCharCodeAt_singleton, hslice_list]",
    "  unfold tsRange",
    "  by_cases hgt : (s.length : Int) > start",
    "  · simp only [hgt, ↓reduceIte]",
    "    have hsub : ((s.length : Int) - start).toNat = s.toList.length - start.toNat := by omega",
    "    rw [hsub]",
    "    conv => lhs; rw [hs0]",
    "    unfold tsStringCharCodeAt",
    "    exact tsRangeNat_map_charCodeAt s.toList start.toNat (s.toList.length - start.toNat) rfl",
    "  · have hle : s.toList.length ≤ start.toNat := by omega",
    "    simp [hgt, List.drop_eq_nil_of_le hle]",
    "",
    ...sortPrelude,
    ...(opaqueDecls ? [opaqueDecls, ""] : []),
    oldUnit.defsCode,
    "",
    newUnit.defsCode,
    "",
    stmt,
    `#print axioms ${theoremName}`,
    "",
  ].join("\n");
}

export function proofCandidates(oldUnit: TranslatedUnit, newUnit: TranslatedUnit, bounds: ParamBound[] = []): string[] {
  const hypNames = bounds.flatMap((b) => [`${b.leanName}_lo`, `${b.leanName}_hi`]);
  const allEntryParams = [
    ...mergeEntryAbstractParams(oldUnit.entry.abstractParams, newUnit.entry.abstractParams),
    ...oldUnit.entry.params,
  ];
  const intros = [...allEntryParams.map((p) => p.leanName), ...hypNames].join(" ");
  const intro = intros ? `intro ${intros}; ` : "";
  const defsList = [
    ...oldUnit.functions.map((f) => f.leanName),
    ...newUnit.functions.map((f) => f.leanName),
    ...oldUnit.consts,
    ...newUnit.consts,
    "tsIntercalate",
    "tsStringSplit",
    "tsListFindD",
    "tsListGet",
    "tsListGetD",
    "tsOption_elim_eq_match",
    "Option.orElse",
  ];
  const defs = defsList.join(", ");
  const richDefs = [...defsList, ...LOOP_LEMMAS, ...ASYNC_DEFS, ...EXCEPT_DEFS].join(", ");
  const boolParams = oldUnit.entry.params.filter((p) => p.type === "Bool").map((p) => p.leanName);
  const caseParams = oldUnit.entry.params
    .filter((p) => isOptionType(p.type) || isAsyncType(p.type) || p.type === "TsErr" || isTaggedUnionType(p.type) || isTypeofUnionType(p.type))
    .map((p) => p.leanName);

  // Bounded-domain candidates (single bounded Int parameter): enumerate the
  // range by omega + rcases, then close each concrete case.
  const bounded: string[] = [];
  if (bounds.length === 1) {
    const b = bounds[0]!;
    const span = b.hi - b.lo + 1;
    if (span >= 1 && span <= 512) {
      const vals = Array.from({ length: span }, (_, i) => b.lo + i);
      const disj = vals.map((v) => `${b.leanName} = ${v}`).join(" ∨ ");
      const pats = vals.map(() => "rfl").join(" | ");
      const enumTactic = (closer: string): string =>
        `by\n  intro ${intros};\n  have ${b.leanName}_cases : ${disj} := by omega\n  rcases ${b.leanName}_cases with ${pats} <;> ${closer}`;
      bounded.push(
        enumTactic("rfl"),
        enumTactic(`simp [${defs}]`),
        enumTactic("decide"),
      );
    }
  }

  const charCodeAtCandidates: string[] = [];
  if (oldUnit.defsCode.includes("tsStringCharCodeAt") || newUnit.defsCode.includes("tsStringCharCodeAt")) {
    const calls = new Set<string>();
    const loopVars = new Set<string>();
    const src = `${oldUnit.defsCode}\n${newUnit.defsCode}`;
    // Mask string-literal interiors (preserving indices) so regexes never match or splice text from TS string literals.
    const srcNoStrings = src.replace(/"(?:\\.|[^"\\])*"/g, (lit) => `"${" ".repeat(lit.length - 2)}"`);
    for (const lm of srcNoStrings.matchAll(/List\.foldl \(fun \((?:[^()]|\([^()]*\))*\) \(([A-Za-z0-9_]+) : (?:[^()]|\([^()]*\))*\) =>/g)) {
      loopVars.add(lm[1]!);
    }
    const re = /\(tsStringCharCodeAt /g;
    let m: RegExpExecArray | null;
    while ((m = re.exec(srcNoStrings)) !== null) {
      let depth = 0;
      let end = m.index;
      for (; end < srcNoStrings.length; end++) {
        if (srcNoStrings[end] === "(") depth++;
        else if (srcNoStrings[end] === ")") { depth--; if (depth === 0) break; }
      }
      if (depth === 0 && !/[;\r\n#]/.test(srcNoStrings.slice(m.index + 1, end))) {
        calls.add(src.slice(m.index + 1, end));
      }
    }
    const boundStrVars = new Set<string>();
    for (const bm of srcNoStrings.matchAll(/\(fun \(([A-Za-z0-9_]+) : String\) =>/g)) {
      boundStrVars.add(bm[1]!);
    }
    const freeCalls = [...calls].filter((c) => {
      const mStr = /^tsStringCharCodeAt ([A-Za-z0-9_]+) /.exec(c);
      return !(mStr && boundStrVars.has(mStr[1]!));
    });
    const outerCalls = freeCalls.filter((c) => ![...loopVars].some((v) => new RegExp(`\\b${v}\\b`).test(c)));
    const innerCalls = freeCalls.filter((c) => !outerCalls.includes(c));
    const boolSimp =
      "simp only [Option.isNone_none, Option.isNone_some, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, ↓reduceIte]";
    const outerCases = outerCalls.map((c) => `cases ${c} <;> ${boolSimp}`).join("; ");
    const innerCases = innerCalls.map((c) => `cases ${c} <;> ${boolSimp}`).join("; ");
    const lv = [...loopVars][0] ?? "_x";
    const peelIfs = "repeat (first | rfl | (apply ite_congr (by grind) (fun _ => rfl); intro _))";
    const foldStep = `congr 2; funext _a ${lv}; cases _a <;> (try rfl); ${innerCases}; grind`;
    if (outerCalls.length > 0 && innerCalls.length === 0) {
      charCodeAtCandidates.push(`by ${intro}simp only [${defs}]; ${outerCases}; all_goals (try grind)`);
    } else if (outerCalls.length > 0 && innerCalls.length > 0) {
      charCodeAtCandidates.push(
        `by ${intro}simp only [${defs}]; ${outerCases}; all_goals (${peelIfs}); all_goals (${foldStep})`,
      );
    } else if (innerCalls.length > 0) {
      charCodeAtCandidates.push(
        `by ${intro}simp only [${defs}]; all_goals (${peelIfs}); all_goals (${foldStep})`,
      );
    }
    if (srcNoStrings.includes("tsStringSplit") && srcNoStrings.includes("tsSlice") && srcNoStrings.includes("List.foldl")) {
      const sliceRe = /\(tsSlice ([A-Za-z0-9_]+) ([0-9]+) \(\1\.length : Int\)\)/g;
      const sliceArgs = new Set<string>();
      let sm: RegExpExecArray | null;
      while ((sm = sliceRe.exec(srcNoStrings)) !== null) {
        sliceArgs.add(`${sm[1]} ${sm[2]}`);
      }
      for (const sa of sliceArgs) {
        const strName = sa.split(" ")[0]!;
        const foldRewrites = [
          srcNoStrings.includes("List.all") ? "← tsFoldl_early_false_all_map" : "",
          srcNoStrings.includes("List.any") ? "← tsFoldl_early_true_any_map" : "",
        ].filter(Boolean);
        if (foldRewrites.length === 0) continue;
        // Keep `tsStringSplit` folded so `← tsRange_map_charCodeAt` matches it before unfolding.
        const fnDefsOnly = defsList.filter((d) => d !== "tsStringSplit");
        const rwList = [...fnDefsOnly, `← tsRange_map_charCodeAt ${sa} (by omega)`, ...foldRewrites, "tsBool_ite_not_false", "tsBool_ite_false", "tsBool_ite_true", "Bool.not_not"].join(", ");
        const outerClose = outerCalls.map((c) => `(cases ${c} <;> ${boolSimp} <;> grind)`).join(" | ");
        const innerClose = innerCalls.length > 0 ? innerCalls[0]! : `tsStringCharCodeAt ${strName} _i`;
        const bodyClosers = [
          `(congr 2; funext _a _i; cases _a <;> (try rfl); cases ${innerClose.replace(new RegExp(`\\b${lv}\\b`, "g"), "_i")} <;> ${boolSimp} <;> grind)`,
          ...(outerClose ? [outerClose] : []),
          "grind",
        ].join(" | ");
        const introLine = intros ? `  intro ${intros}\n` : "";
        charCodeAtCandidates.push(
          `by\n${introLine}  simp only [${rwList}]\n  simp only [Bool.not_or, Bool.and_assoc]\n  repeat (any_goals apply tsBool_and_congr)\n  all_goals first | rfl | ${bodyClosers}`,
        );
        charCodeAtCandidates.push(
          `by\n${introLine}  simp only [${rwList}]\n  simp only [Bool.not_and, Bool.or_assoc]\n  repeat (any_goals apply tsBool_or_congr)\n  all_goals first | rfl | ${bodyClosers}`,
        );
      }
    }
  }

  const ruleTableCandidates: string[] = [];
  const bothForTables = `${oldUnit.defsCode}\n${newUnit.defsCode}`;
  if (
    bothForTables.includes("tsRegexTest_") &&
    (bothForTables.includes("List.foldl") || bothForTables.includes("List.find?"))
  ) {
    // Linear-time O(N) rule-table unfolding (omits List.foldl_cons so tsFoldl_isSome_cons /
    // tsFoldl_match_cons fire first and short-circuit each row via Option.or without 2^N blowup).
    const ruleTableDefs = [
      ...defsList.filter((d) => d !== "Option.orElse" && d !== "tsOption_elim_eq_match"),
      "tsFoldl_isSome_cons",
      "tsFoldl_match_cons",
      "List.foldl_nil",
      "tsListFind?_cons",
      "List.find?_nil",
      "tsOption_or_ite",
      "tsOption_or_some",
      "tsOption_or_none",
      "tsOption_getD_ite",
      "tsOption_elim_ite",
      "tsOption_map_ite",
      "tsOption_bind_ite",
      "Option.elim_none",
      "Option.elim_some",
      "Option.getD_none",
      "Option.getD_some",
      "Option.map_some",
      "Option.map_none",
      "Bool.or_false",
      "Bool.false_or",
      "Bool.and_true",
      "Bool.true_and",
      "Bool.or_true",
      "Bool.true_or",
      "Bool.and_false",
      "Bool.false_and",
      "Bool.false_eq_true",
      "↓reduceIte",
    ].join(", ");
    ruleTableCandidates.push(
      `by ${intro}simp only [${ruleTableDefs}]`,
      `by ${intro}simp only [${ruleTableDefs}, Bool.or_eq_true, tsIte_or]`,
      `by ${intro}simp only [${ruleTableDefs}]; grind (splits := 32)`,
    );
  }
  const findCandidates: string[] = [];
  if (oldUnit.defsCode.includes("List.find?") || newUnit.defsCode.includes("List.find?")) {
    // Keep Option.orElse and Option.elim folded so tsOption_or_ite / tsOption_elim_ite fire.
    const findDefs = [...defsList.filter((d) => d !== "Option.orElse" && d !== "tsOption_elim_eq_match"), ...LOOP_LEMMAS].join(", ");
    findCandidates.push(
      `by ${intro}simp [${findDefs}]; grind (splits := 32)`,
      `by ${intro}simp [${findDefs}]; repeat (first | rfl | (apply ite_congr (by simp [eq_comm]) (fun _ => rfl); intro _))`,
    );
  }
  const startsWithCandidates: string[] = [];
  const swSrc = `${oldUnit.defsCode}\n${newUnit.defsCode}`;
  const usesZipFind = swSrc.includes("tsListFindIndex") && swSrc.includes("List.zipIdx");
  const fnNames = [
    ...oldUnit.functions.map((f) => f.leanName),
    ...newUnit.functions.map((f) => f.leanName),
  ].join(", ");
  const constNames = [...oldUnit.consts, ...newUnit.consts].join(", ");
  const zipRewrite = usesZipFind
    ? "(try repeat rw [tsListFindIndex_zipIdx_getD_nullish]); (try repeat rw [tsListFindIndex_zipIdx_getD_some]); (try repeat rw [tsListFindIndex_zipIdx_getD_id]); "
    : "";
  if (usesZipFind) {
    const zipSimp = [
      ...oldUnit.consts,
      ...newUnit.consts,
      "List.zipIdx_cons",
      "List.zipIdx_nil",
      "tsListFind?_cons",
      "List.find?_nil",
      "tsOption_elim_ite",
      "Option.elim_some",
      "Option.elim_none",
    ].join(", ");
    startsWithCandidates.push(
      `by ${intro}dsimp only [${fnNames}]; ${zipRewrite}simp only [${zipSimp}]; grind (splits := 32)`,
    );
  }
  if (swSrc.includes("String.startsWith") && swSrc.includes("tsStringGet")) {
    // Find any string variable indexed at 0 (`tsStringGet s 0`) and its bound expression if `let`-defined.
    const swTargets = new Map<string, string>();
    for (const m of swSrc.matchAll(/\(tsStringGet ([A-Za-z0-9_]+) 0\)/g)) {
      const v = m[1]!;
      if (swTargets.has(v)) continue;
      // Check if `let v : String := <expr>;` binds `v` in defsCode
      const letPat = new RegExp(`\\(let ${v} : String := `);
      const lm = letPat.exec(swSrc);
      if (lm) {
        let depth = 0;
        let idx = lm.index + lm[0].length;
        const start = idx;
        for (; idx < swSrc.length; idx++) {
          const ch = swSrc[idx];
          if (ch === "(") depth++;
          else if (ch === ")") depth--;
          else if (ch === ";" && depth === 0) break;
        }
        swTargets.set(v, swSrc.slice(start, idx).trim());
      } else {
        swTargets.set(v, v);
      }
    }
    const singleChars: string[] = [];
    for (const m of swSrc.matchAll(/\(tsStringGet [A-Za-z0-9_]+ 0\) = some "([^"\\])"/g)) {
      if (!singleChars.includes(m[1]!)) singleChars.push(m[1]!);
    }
    const unfoldSimp = [
      ...(constNames ? [constNames] : []),
      "List.foldl_cons",
      "List.foldl_nil",
      "List.zipIdx_cons",
      "List.zipIdx_nil",
      "tsListFind?_cons",
      "List.find?_nil",
      "tsOption_elim_ite",
      "Option.elim_some",
      "Option.elim_none",
      "tsStringStartsWith_eq_isPrefix",
      "tsStringGet",
      "Int.not_lt.mpr (Int.le_refl 0)",
      "↓reduceIte",
      "Int.toNat_zero",
    ].join(", ");
    const buildConsCases = (chars: string[], idx: number, hypsSoFar: string[]): string => {
      if (idx >= chars.length) {
        const simpArgs = [...hypsSoFar, "tsListIsPrefix"].join(", ");
        return `simp [${simpArgs}]; grind (splits := 32)`;
      }
      const ch = chars[idx]!;
      const h = `_hc${idx}`;
      const hs = `_hs${idx}`;
      const charLit = ch === "'" ? `'\\''` : `'${ch}'`;
      const strLit = JSON.stringify(ch);
      const rest = buildConsCases(chars, idx + 1, [...hypsSoFar, h]);
      return `by_cases ${h} : _c = ${charLit}; { subst ${h}; have ${hs} : String.singleton ${charLit} = ${strLit} := rfl; simp [tsListIsPrefix, ${hs}] }; { ${rest} }`;
    };
    for (const [, exprCode] of swTargets) {
      const consBody = buildConsCases(singleChars.slice(0, 6), 0, []);
      startsWithCandidates.push(
        `by ${intro}dsimp only [${fnNames}]; ${zipRewrite}simp only [${unfoldSimp}]; generalize (${exprCode}).toList = _cs; cases _cs with | nil => simp [tsListIsPrefix] | cons _c _rest => simp only [List.getElem?_cons_zero, Option.some.injEq, tsSingleton_eq_iff, tsListIsPrefix]; ${consBody}`,
      );
    }
  }

  const exceptCandidates: string[] = [];
  const usesExcept =
    oldUnit.defsCode.includes("Except.") ||
    newUnit.defsCode.includes("Except.") ||
    oldUnit.defsCode.includes("TsOutcome") ||
    newUnit.defsCode.includes("TsOutcome") ||
    oldUnit.defsCode.includes("TsErr") ||
    newUnit.defsCode.includes("TsErr");
  if (usesExcept) {
    const exDefs = [...defsList, ...EXCEPT_DEFS].join(", ");
    exceptCandidates.push(
      `by ${intro}simp [${exDefs}]; grind`,
      `by ${intro}simp [${exDefs}]; repeat (split <;> simp_all [${exDefs}]) <;> grind`,
    );
  }

  const rangeShiftCandidates: string[] = [];
  const usesRangeDown =
    oldUnit.defsCode.includes("tsRangeDown") || newUnit.defsCode.includes("tsRangeDown");
  if (usesRangeDown) {
    const splitFlag = oldUnit.entry.params
      .filter((p) => p.type === "Bool" || (isOptionType(p.type) && p.type.elem === "Bool"))
      .slice(0, 2)
      .map((p) => (p.type === "Bool" ? `cases ${p.leanName} <;> ` : `rcases ${p.leanName} with _ | (_ | _) <;> `))
      .join("");
    const fnOnlyDefs = [
      ...oldUnit.functions.map((f) => f.leanName),
      ...newUnit.functions.map((f) => f.leanName),
      ...oldUnit.consts,
      ...newUnit.consts,
    ].join(", ");
    const shiftBody = `simp only [${fnOnlyDefs}, Option.getD_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte, Prod.eta]; (try rw [tsFoldl_tsRangeDown_shift]); (try rw [tsFoldl_tsRange_shift])`;
    const leaf = "first | rfl | omega | (funext _a _k; grind)";
    let peelCongr = leaf;
    for (let i = 0; i < 5; i++) {
      peelCongr = `first | rfl | omega | (funext _a _k; grind) | (congr 1; all_goals (${peelCongr}))`;
    }
    rangeShiftCandidates.push(
      `by ${intro}${splitFlag}(${shiftBody}; all_goals (try grind))`,
      `by ${intro}${splitFlag}(${shiftBody}; all_goals (${peelCongr}))`,
    );
  }

  // Point-free / partially-applied unchanged helper equivalence (`List.any ... (old_h r1 r2)` vs
  // `List.any ... (new_h r1 r2)`): prove `old_h = new_h` via `funext ...; rfl` for identical helper defs.
  const partialHelperCandidates: string[] = [];
  const extractDefBlock = (code: string, defName: string): string | undefined => {
    const marker = `def ${defName} `;
    const idx = code.indexOf(marker);
    if (idx < 0) return undefined;
    const nextDef = code.indexOf("\ndef ", idx + marker.length);
    return (nextDef >= 0 ? code.slice(idx, nextDef) : code.slice(idx)).trim();
  };
  const newFnByLean = new Map(newUnit.functions.map((f) => [f.leanName, f]));
  const helperEqPairs: Array<{ oldName: string; newName: string; arity: number }> = [];
  for (const oldFn of oldUnit.functions) {
    if (oldFn.leanName === oldUnit.entry.leanName || !oldFn.leanName.startsWith("old_")) continue;
    const newName = `new_${oldFn.leanName.slice(4)}`;
    const newFn = newFnByLean.get(newName);
    if (!newFn) continue;
    const oldArity = (oldFn.abstractParams?.length ?? 0) + oldFn.params.length;
    const newArity = (newFn.abstractParams?.length ?? 0) + newFn.params.length;
    if (oldArity < 1 || oldArity !== newArity) continue;
    const oldBlock = extractDefBlock(oldUnit.defsCode, oldFn.leanName);
    const newBlock = extractDefBlock(newUnit.defsCode, newName);
    if (oldBlock && newBlock && oldBlock.replace(/\bold_/g, "new_") === newBlock) {
      helperEqPairs.push({ oldName: oldFn.leanName, newName, arity: oldArity });
    }
  }
  if (helperEqPairs.length > 0) {
    const eqStmts = helperEqPairs.map(
      ({ oldName, newName, arity }, idx) =>
        `have _heq_${idx} : ${oldName} = ${newName} := (by funext ${Array.from({ length: arity }, (_, j) => `_p${j}`).join(" ")}; rfl)`,
    );
    const eqNames = helperEqPairs.map((_, idx) => `_heq_${idx}`).join(", ");
    const eqFnSet = new Set(helperEqPairs.flatMap(({ oldName, newName }) => [oldName, newName]));
    const keptDefs = defsList.filter((n) => !eqFnSet.has(n)).join(", ");
    const keptRichDefs = [...defsList.filter((n) => !eqFnSet.has(n)), ...LOOP_LEMMAS, ...ASYNC_DEFS, ...EXCEPT_DEFS].join(", ");
    partialHelperCandidates.push(
      `by ${intro}${eqStmts.join("; ")}; simp only [${eqNames}, ${keptDefs}]; grind (splits := 32)`,
      `by ${intro}${eqStmts.join("; ")}; simp [${eqNames}, ${keptRichDefs}]; grind (splits := 32)`,
    );
  }

  const listGetCandidates: string[] = [];
  if (/\btsListGet\b/.test(oldUnit.defsCode) || /\btsListGet\b/.test(newUnit.defsCode)) {
    const listGetDefs = defsList.filter((d) => d !== "tsListGet").join(", ");
    listGetCandidates.push(
      `by ${intro}simp only [${listGetDefs}, tsListGet_cons, tsListGet_nil]; grind (splits := 32)`,
    );
  }

  const foldlBodyCandidates: string[] = [];
  if (oldUnit.defsCode.includes("List.foldl") && newUnit.defsCode.includes("List.foldl")) {
    const foldFnDefs = [
      ...oldUnit.functions.map((f) => f.leanName),
      ...newUnit.functions.map((f) => f.leanName),
      ...oldUnit.consts,
      ...newUnit.consts,
    ].join(", ");
    const bothSrc = `${oldUnit.defsCode}\n${newUnit.defsCode}`;
    const hasMixedListGet = bothSrc.includes("tsListGetD") && /\btsListGet\b/.test(bothSrc);
    const foldSimp = hasMixedListGet ? `${foldFnDefs}, tsListGetD_eq_getD_tsListGet` : foldFnDefs;
    foldlBodyCandidates.push(
      `by ${intro}dsimp only [${foldFnDefs}]; (first | (congr 1; congr 1; congr 1; congr 1; funext _a _x) | (congr 1; congr 1; congr 1; funext _a _x)); simp [${foldSimp}]; grind (splits := 64)`,
    );
    if (bothSrc.includes("Option.elim")) {
      const stepCloser =
        "(intro _ _ _; rfl); (intro _ _ _; rfl); (intro _s _x _hs; dsimp only; constructor; (intro _r _h; grind (splits := 32)); (intro _h; grind (splits := 32)))";
      foldlBodyCandidates.push(
        `by ${intro}dsimp only [${foldFnDefs}]; (first | (apply tsFoldl_early_join_elim_inv (inv := fun _ => True); ${stepCloser}; trivial) | (symm; apply tsFoldl_early_join_elim_inv (inv := fun _ => True); ${stepCloser}; trivial) | (apply tsFoldl_early_join_elim_inv (inv := fun (n : Int) => 0 ≤ n); ${stepCloser}; omega) | (symm; apply tsFoldl_early_join_elim_inv (inv := fun (n : Int) => 0 ≤ n); ${stepCloser}; omega))`,
      );
    }
  }

  const stringPrefixCandidates: string[] = [];
  if (
    (oldUnit.defsCode.includes('" ++ ') || newUnit.defsCode.includes('" ++ ')) &&
    (oldUnit.defsCode.includes("decide (") || newUnit.defsCode.includes("decide ("))
  ) {
    stringPrefixCandidates.push(
      `by ${intro}simp [${richDefs}, tsString_append_eq_iff]; repeat (split <;> try simp_all [${richDefs}])`,
    );
  }
  if (
    oldUnit.entry.returnType === "String" &&
    (oldUnit.defsCode.includes(" ++ ") || newUnit.defsCode.includes(" ++ "))
  ) {
    const unionSplit =
      caseParams.length >= 1
        ? `cases ${caseParams[0]!} <;> (try rename_i _u1; cases _u1) <;> (try rename_i _u2; cases _u2) <;> `
        : "";
    stringPrefixCandidates.push(
      `by ${intro}${unionSplit}simp [${defs}]; all_goals (try apply String.ext; simp [String.toList_append, List.append_assoc])`,
    );
  }

  const mapSetCandidates: string[] = [];
  const bothDefsSrc = `${oldUnit.defsCode}\n${newUnit.defsCode}`;
  if (/\bts(MapGet|MapHas|MapSize|SetSize)\b/.test(bothDefsSrc)) {
    const msDefs = [...defsList, "tsMapGet", "tsMapGetRev", "tsMapHas", "tsMapSize", "tsSetSize", "tsDedup"].join(", ");
    mapSetCandidates.push(
      `by ${intro}simp [${msDefs}]`,
      `by ${intro}simp [${msDefs}]; grind (splits := 32)`,
      `by ${intro}simp [${msDefs}]; repeat (first | rfl | decide | (apply And.intro) | (split <;> try simp_all [${msDefs}]) | grind)`,
      `by ${intro}simp [${msDefs}, ${LOOP_LEMMAS.join(", ")}]; grind (splits := 32)`,
    );
  }

  const hofPredNormCandidates: string[] = [];
  if (/\bList\.(any|all|filter|find\?)\b/.test(bothDefsSrc)) {
    const normDefs = [...defsList, ...LOOP_LEMMAS, "tsNot_decide", "Int.not_lt", "Int.not_le", "ge_iff_le", "gt_iff_lt", "Classical.not_not"].join(", ");
    hofPredNormCandidates.push(
      `by ${intro}simp [${normDefs}]`,
      `by ${intro}simp [${normDefs}]; grind (splits := 32)`,
    );
  }

  const rangeZipIdxCandidates: string[] = [];
  if (bothDefsSrc.includes("List.zipIdx") && bothDefsSrc.includes("tsRange")) {
    const rzDefs = defsList.filter((d) => d !== "tsListGet" && d !== "tsListGetD").join(", ");
    const rzLoops = LOOP_LEMMAS.filter((d) => d !== "tsListGetD_eq_getD_tsListGet").join(", ");
    rangeZipIdxCandidates.push(
      `by ${intro}simp only [${rzDefs}, tsRange_eq_map_zipIdx, List.foldl_map, List.map_map, List.nil_append, Function.comp_def, ${rzLoops}]; repeat (first | rfl | (apply tsList_foldl_congr; intro _a _p _hp; simp [tsListGetD_of_mem_zipIdx _hp, tsListGet_of_mem_zipIdx _hp]; try grind) | (apply tsList_map_congr; intro _p _hp; simp [tsListGetD_of_mem_zipIdx _hp, tsListGet_of_mem_zipIdx _hp]; try grind) | congr 1); all_goals (try grind)`,
    );
  }

  const sortCandidates: string[] = [];
  if (bothDefsSrc.includes("tsListSort")) {
    const sortDefs = [...defsList, "tsListFindIndex", "tsMapGet", "tsMapGetRev", "tsCmpSign"].join(", ");
    const sortFullDefs = [
      ...defsList,
      "tsListSort",
      "tsCmpConsistent",
      "tsStableSortCore",
      "tsSortInsert",
      "tsCmpSign",
      "tsListFindIndex",
      "tsMapGet",
      "tsMapGetRev",
    ].join(", ");
    const sortRichDefs = [...defsList, ...LOOP_LEMMAS, "tsListFindIndex", "tsMapGet", "tsMapGetRev", "tsCmpSign"].join(", ");
    const cmpCloser = `(simp [${sortDefs}]; first | grind (splits := 32) | (cases _a <;> cases _b <;> simp [${sortDefs}] <;> try grind))`;
    const cmpCloserMem = `(simp_all [${sortDefs}, List.mem_filter]; first | grind (splits := 32) | (cases _a <;> cases _b <;> simp_all [${sortDefs}] <;> try grind))`;
    const sortStep = `(apply tsListSort_congr; intro _a _b _ha _hb; ${cmpCloser})`;
    const sortStep2 = `(apply tsListSort_congr2; first | rfl | (simp [${sortRichDefs}]; try grind); intro _a _b _ha _hb; ${cmpCloserMem})`;
    sortCandidates.push(
      `by ${intro}simp only [${defs}]; repeat (first | rfl | ${sortStep} | congr 1); all_goals (try grind)`,
      `by ${intro}simp only [${richDefs}]; repeat (first | rfl | ${sortStep2} | congr 1 | (split <;> try simp_all [${sortRichDefs}])); all_goals (try grind)`,
      `by ${intro}simp [${sortFullDefs}, tsListSort_length_of_key]`,
    );
  }

  const candidates = [
    ...bounded,
    // Definitional equality: rename / extract-variable / extract-function /
    // if<->ternary often make both sides the same term once unfolded.
    `by ${intro}rfl`,
    ...ruleTableCandidates,
    `by ${intro}cases ${boolParams[0] ?? ""} <;> simp [${defs}]`,
    `by ${intro}simp [${defs}]`,
    ...partialHelperCandidates,
    ...sortCandidates,
    ...exceptCandidates,
    ...charCodeAtCandidates,
    ...findCandidates,
    ...startsWithCandidates,
    ...rangeShiftCandidates,
    ...listGetCandidates,
    ...mapSetCandidates,
    ...hofPredNormCandidates,
    ...rangeZipIdxCandidates,
    ...foldlBodyCandidates,
    ...stringPrefixCandidates,
    `by ${intro}simp [${richDefs}]`,
    `by ${intro}simp only [${defs}]; grind`,
    `by ${intro}simp only [${defs}]; omega`,
    `by ${intro}simp only [${defs}]; split <;> grind`,
    `by ${intro}simp only [${defs}]; split <;> omega`,
    `by ${intro}grind [${defs}]`,
    `by ${intro}simp only [${richDefs}]; simp`,
    `by ${intro}simp [${richDefs}]; grind (splits := 32)`,
    `by ${intro}simp [${richDefs}]; repeat (split <;> try simp_all [${richDefs}])`,
    `by ${intro}simp only [${richDefs}]; repeat (split <;> simp_all [${richDefs}])`,
  ].filter((c, i, arr) => arr.indexOf(c) === i);

  // Case splits on Option / TsAsync parameters (and nested cases for up to 2).
  if (caseParams.length >= 1) {
    const p0 = caseParams[0]!;
    candidates.push(
      `by ${intro}cases ${p0} <;> simp [${richDefs}]`,
      `by ${intro}cases ${p0} <;> simp [${richDefs}] <;> grind`,
      `by ${intro}cases ${p0} <;> simp [${richDefs}] <;> split <;> try split <;> simp_all [${richDefs}] <;> grind`,
    );
    if (caseParams.length >= 2) {
      const p1 = caseParams[1]!;
      candidates.push(
        `by ${intro}cases ${p0} <;> cases ${p1} <;> simp [${richDefs}]`,
        `by ${intro}cases ${p0} <;> cases ${p1} <;> simp [${richDefs}] <;> grind`,
      );
    }
  }

  // Case-split on the result of a TsAsync-returning function parameter applied to an input.
  const hasAsyncFunParam = oldUnit.entry.params.some((p) => typeof p.type !== "string" && p.type.kind === "fun");
  if (hasAsyncFunParam) {
    candidates.push(
      `by ${intro}simp only [${richDefs}]; split <;> simp_all [${richDefs}]`,
      `by ${intro}simp only [${richDefs}]; split <;> simp_all [${richDefs}] <;> grind`,
      `by ${intro}simp only [${richDefs}]; repeat (split <;> simp_all [${richDefs}])`,
    );
  }

  // List-induction candidates (appended last, so kernels the tactics above
  // already close never pay for them).
  const listParams = oldUnit.entry.params.filter((p) => isListType(p.type));
  if (listParams.length > 0) {
    const lp = listParams[0]!.leanName;
    candidates.push(
      `by ${intro}induction ${lp} <;> simp_all [${defs}]`,
      `by ${intro}induction ${lp} <;> simp_all [${richDefs}]`,
      `by ${intro}induction ${lp} <;> simp_all [${richDefs}] <;> grind`,
      `by ${intro}simp [${richDefs}]; congr 1; funext _a _x; grind`,
      `by ${intro}simp [${richDefs}]; congr 1; funext _a _x; repeat (split <;> simp_all [${richDefs}]) <;> grind`,
    );
  }
  if (oldUnit.defsCode.includes("List.foldl") || newUnit.defsCode.includes("List.foldl")) {
    candidates.push(
      `by ${intro}simp [${richDefs}]; repeat (first | grind | (split <;> try simp_all [${richDefs}]) | (congr 1; try funext _a _x))`,
    );
  }
  // `cases <empty>` candidate is invalid when there are no Bool params.
  return candidates.filter((c) => !c.includes("cases  <;>"));
}

export function resolveLeanBinary(): string {
  const fromEnv = process.env.REPROOF_LEAN;
  if (fromEnv) return fromEnv;
  const elanLean = join(homedir(), ".elan", "bin", "lean");
  if (existsSync(elanLean)) return elanLean;
  return "lean";
}

export const STANDARD_LEAN_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

export function parseLeanAxioms(output: string): { axioms: string[]; customAxioms: string[] } {
  const m = /depends on axioms:\s*\[([^\]]*)\]/.exec(output);
  if (!m) return { axioms: [], customAxioms: [] };
  const axioms = m[1]!
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);
  const customAxioms = axioms.filter((a) => !STANDARD_LEAN_AXIOMS.has(a));
  return { axioms, customAxioms };
}

export interface LeanRun {
  ok: boolean;
  output: string;
  axioms: string[];
  customAxioms: string[];
}

export function runLean(filePath: string, cwd: string, timeoutMs: number): LeanRun {
  const bin = resolveLeanBinary();
  const res = spawnSync(bin, [filePath], { cwd, timeout: timeoutMs, encoding: "utf8", maxBuffer: 10 * 1024 * 1024 });
  if (res.error) {
    const err = res.error as NodeJS.ErrnoException;
    if (err.code === "ENOENT") {
      throw new Error(
        `could not find the Lean executable ('${bin}'). Install Lean via elan (https://lean-lang.org/install) ` +
          `or set REPROOF_LEAN=/path/to/lean.`,
      );
    }
    if (err.code === "ETIMEDOUT") {
      return {
        ok: false,
        output: `(timeout after ${timeoutMs}ms)\n${res.stdout ?? ""}${res.stderr ?? ""}`,
        axioms: [],
        customAxioms: [],
      };
    }
    throw err;
  }
  const timedOut = res.signal !== null;
  const output = timedOut
    ? `(timeout after ${timeoutMs}ms)\n${res.stdout ?? ""}${res.stderr ?? ""}`
    : `${res.stdout ?? ""}${res.stderr ?? ""}`;
  const { axioms, customAxioms } = parseLeanAxioms(output);
  return {
    ok: !timedOut && res.status === 0 && customAxioms.length === 0,
    output,
    axioms,
    customAxioms,
  };
}
