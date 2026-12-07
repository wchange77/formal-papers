module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Papers.arxiv_2203_11826.HLRA
public import Papers.arxiv_2203_11826.RAUndecidable
public import Papers.arxiv_2203_11826.UndecidableAbstract

import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Reduce
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Undecidability of LTL Model Checking for General RPDS (Theorem 1)

Part 2 of the formalization of Theorem 1 (`th:undecidable`, `main.tex:829-877`) of Takata, Senda,
and Seki (`arXiv:2203.11826v1`): constructs the polynomial-size primitive recursive many-one
reduction `raInstToRPDSModelCheck : FinRAInstance → FinRPDSModelCheckInstance` and proves
`not_computablePred_rpdsModelCheck : ¬ ComputablePred RPDSModelCheckProblem` unconditionally
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2203_11826.canonList`, `pushGuardLabels`, `liftRuleLabels`, `botPopRuleLabels`:
  polynomial-size canonical label-list generators for `(k + 1)`-register guards.
* `Papers.arxiv_2203_11826.raInstToAtomRA`, `raInstToRPDSModelCheck`: primitive recursive
  many-one reduction from `RAUniversalityProblem` to `RPDSModelCheckProblem`.

## Main results

* `Papers.arxiv_2203_11826.raUniversality_iff_rpdsModelCheck_inst`: exact equivalence
  `RAUniversalityProblem inst ↔ RPDSModelCheckProblem (raInstToRPDSModelCheck inst)`.
* `Papers.arxiv_2203_11826.primrec_raInstToRPDSModelCheck`: primitive recursiveness of
  `raInstToRPDSModelCheck`.
* `Papers.arxiv_2203_11826.not_computablePred_rpdsModelCheck`: unconditional undecidability of
  `RPDSModelCheckProblem` under standard Lean axioms (Theorem 1, `th:undecidable`,
  `main.tex:829-832`).
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-! ### Canonical label lists and polynomial-size guard families -/

/-- Largest index `j < n` whose entry in `xs` equals `xs.getD i 0` (defaulting to `0`). -/
private def maxMatch (n : ℕ) (xs : List ℕ) (i : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => if xs.getD j 0 = xs.getD i 0 then j else acc) 0

/-- Canonicalize the first `n` entries of `xs` into labels in `0 .. n - 1` preserving exact
equality: each `i < n` maps to `maxMatch n xs i`. -/
def canonList (n : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range n).map (maxMatch n xs)

private lemma canonList_length (n : ℕ) (xs : List ℕ) : (canonList n xs).length = n := by
  simp [canonList]

private lemma canonList_getD (n : ℕ) (xs : List ℕ) (i : Fin n) :
    (canonList n xs).getD i.1 0 = maxMatch n xs i.1 := by
  have hi : i.1 < (canonList n xs).length := by rw [canonList_length]; exact i.2
  rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp [canonList]

private lemma foldl_maxMatch_spec (n : ℕ) (xs : List ℕ) (i : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, x < n) :
    ∀ acc : ℕ,
      (i ∈ l →
        l.foldl (fun a j => if xs.getD j 0 = xs.getD i 0 then j else a) acc < n ∧
        xs.getD (l.foldl (fun a j => if xs.getD j 0 = xs.getD i 0 then j else a) acc) 0 =
          xs.getD i 0) ∧
      ((acc < n ∧ xs.getD acc 0 = xs.getD i 0) →
        l.foldl (fun a j => if xs.getD j 0 = xs.getD i 0 then j else a) acc < n ∧
        xs.getD (l.foldl (fun a j => if xs.getD j 0 = xs.getD i 0 then j else a) acc) 0 =
          xs.getD i 0) := by
  induction l with
  | nil =>
    intro acc
    exact ⟨fun h => (by cases h), id⟩
  | cons x tl ih =>
    intro acc
    have hx : x < n := hl x List.mem_cons_self
    have htl : ∀ y ∈ tl, y < n := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons]
    constructor
    · intro hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · simp only [↓reduceIte]
        exact (ih htl i).2 ⟨hx, rfl⟩
      · exact (ih htl _).1 hmem
    · intro hacc
      split_ifs with heq
      · exact (ih htl x).2 ⟨hx, heq⟩
      · exact (ih htl acc).2 hacc

private lemma canonList_getD_spec (n : ℕ) (xs : List ℕ) (i : Fin n) :
    (canonList n xs).getD i.1 0 < n ∧
    xs.getD ((canonList n xs).getD i.1 0) 0 = xs.getD i.1 0 := by
  rw [canonList_getD]
  exact (foldl_maxMatch_spec n xs i.1 (List.range n) (fun x hx => List.mem_range.mp hx) 0).1
    (List.mem_range.mpr i.2)

private lemma canonList_eq_iff (n : ℕ) (xs : List ℕ) (i j : Fin n) :
    (canonList n xs).getD i.1 0 = (canonList n xs).getD j.1 0 ↔
      xs.getD i.1 0 = xs.getD j.1 0 := by
  constructor
  · intro heq
    have hi := (canonList_getD_spec n xs i).2
    have hj := (canonList_getD_spec n xs j).2
    rw [← hi, heq, hj]
  · intro heq
    rw [canonList_getD, canonList_getD]
    simp only [maxMatch, heq]

/-- Core one-element label extension lemma: given `n` values `f : Fin n → D` labeled by `ls` with
values `< n`, any extra value `x : D` can be assigned a label `a < n + 1` preserving exact
equality on `extendAssign f x`. -/
private lemma extendLabel_exists {D : Type*} {n : ℕ} (f : Assignment n D) (ls : List ℕ)
    (hlen : ls.length = n) (hlt : ∀ i : Fin n, ls.getD i.1 0 < n)
    (hspec : ∀ i j : Fin n, ls.getD i.1 0 = ls.getD j.1 0 ↔ f i = f j) (x : D) :
    ∃ a < n + 1,
      (∀ i : Fin (n + 1), (ls ++ [a]).getD i.1 0 < n + 1) ∧
      (∀ i j : Fin (n + 1),
        (ls ++ [a]).getD i.1 0 = (ls ++ [a]).getD j.1 0 ↔
          extendAssign f x i = extendAssign f x j) := by
  have hget_cast : ∀ (a : ℕ) (i : Fin n), (ls ++ [a]).getD i.1 0 = ls.getD i.1 0 := by
    intro a i
    have hi : i.1 < ls.length := by omega
    simp [List.getD, List.getElem?_append_left hi]
  have hget_last : ∀ a : ℕ, (ls ++ [a]).getD n 0 = a := by
    intro a
    simp [List.getD, hlen]
  have hcast : ∀ (i : Fin n), extendAssign f x i.castSucc = f i := fun i =>
    congrFun (restrictAssign_extendAssign f x) i
  by_cases hex : ∃ i₀ : Fin n, f i₀ = x
  · rcases hex with ⟨i₀, hi₀⟩
    let a := ls.getD i₀.1 0
    have ha : a < n := hlt i₀
    refine ⟨a, by omega, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.val_last, hget_last]; omega
      · simp only [Fin.val_castSucc, hget_cast]; have := hlt j; omega
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [extendAssign_last]
        · simp only [Fin.val_last, Fin.val_castSucc, hget_last, hget_cast, extendAssign_last,
            hcast]
          rw [← hi₀]; exact hspec i₀ j'
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.val_last, Fin.val_castSucc, hget_last, hget_cast, extendAssign_last,
            hcast]
          rw [← hi₀]; exact hspec i' i₀
        · simp only [Fin.val_castSucc, hget_cast, hcast]
          exact hspec i' j'
  · refine ⟨n, by omega, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.val_last, hget_last]; omega
      · simp only [Fin.val_castSucc, hget_cast]; have := hlt j; omega
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [extendAssign_last]
        · simp only [Fin.val_last, Fin.val_castSucc, hget_last, hget_cast, extendAssign_last,
            hcast]
          have h1 : n ≠ ls.getD j'.1 0 := by have := hlt j'; omega
          have h2 : x ≠ f j' := fun h => hex ⟨j', h.symm⟩
          exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.val_last, Fin.val_castSucc, hget_last, hget_cast, extendAssign_last,
            hcast]
          have h1 : ls.getD i'.1 0 ≠ n := by have := hlt i'; omega
          have h2 : f i' ≠ x := fun h => hex ⟨i', h⟩
          exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
        · simp only [Fin.val_castSucc, hget_cast, hcast]
          exact hspec i' j'

/-- Polynomial-size (`(k + 1)(k + 2)(k + 3)`) guard list for the `(k + 1)`-RPDS preserving a fixed
`k`-register assignment `θ₀`. -/
def pushGuardLabels (k : ℕ) (θ₀ : List ℕ) : List (List ℕ) :=
  let base := canonList k θ₀
  (List.range (k + 1)).flatMap fun a =>
    (List.range (k + 2)).flatMap fun b =>
      (List.range (k + 3)).map fun t =>
        base ++ [a] ++ base ++ [b, t]

/-- Polynomial-size (`(2k + 2)(2k + 3)`) lifted guard list for a `k`-RA transition guard `l`. -/
def liftRuleLabels (k : ℕ) (l : List ℕ) : List (List ℕ) :=
  let cl := canonList (2 * k + 1) l
  let lLeft := cl.take k
  let lRight := (cl.drop k).take k
  let lTop := cl.getD (2 * k) 0
  (List.range (2 * k + 2)).flatMap fun a =>
    (List.range (2 * k + 3)).map fun b =>
      lLeft ++ [a] ++ lRight ++ [b, lTop]

/-- Polynomial-size (`(k + 1)(k + 2)(k + 3)`) bottom-pop guard list for a `k`-RA accepting
condition `l`, checking `l` on the first `k` left registers and setting all `k + 1` right
registers equal to one another. -/
def botPopRuleLabels (k : ℕ) (l : List ℕ) : List (List ℕ) :=
  let cl := canonList k l
  (List.range (k + 1)).flatMap fun a =>
    (List.range (k + 2)).flatMap fun t =>
      (List.range (k + 3)).map fun b =>
        cl ++ [a] ++ List.replicate (k + 1) b ++ [t]

private lemma getD_append_left_of_lt {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length)
    (d : α) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_append_right_of_le {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i)
    (d : α) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

private lemma getD_replicate_of_lt {α : Type*} (n : ℕ) (x d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n x).getD i d = x := by
  have hi' : i < (List.replicate n x).length := by simp [hi]
  rw [List.getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_replicate]

private lemma pushGuardLabels_sound {k : ℕ} {θ₀ : List ℕ} {l : List ℕ}
    (hl : l ∈ pushGuardLabels k θ₀) (i : Fin k) :
    (regEquivOfLabels (k + 1) l).rel (.left i.castSucc) (.right i.castSucc) = true := by
  simp only [pushGuardLabels, List.mem_flatMap, List.mem_map, List.mem_range] at hl
  rcases hl with ⟨a, _, b, _, t, _, rfl⟩
  simp only [regEquivOfLabels_rel, RegSym.equivFin_left_val,
    RegSym.equivFin_right_val, Fin.val_castSucc, decide_eq_true_eq]
  have hlen : (canonList k θ₀).length = k := canonList_length k θ₀
  have hL : (canonList k θ₀ ++ [a] ++ canonList k θ₀ ++ [b, t]).getD i.1 0 =
      (canonList k θ₀).getD i.1 0 := by
    rw [List.append_assoc, List.append_assoc, getD_append_left_of_lt _ _ (by omega)]
  have hR : (canonList k θ₀ ++ [a] ++ canonList k θ₀ ++ [b, t]).getD (k + 1 + i.1) 0 =
      (canonList k θ₀).getD i.1 0 := by
    have hlen1 : (canonList k θ₀ ++ [a]).length = k + 1 := by simp [hlen]
    rw [List.append_assoc (canonList k θ₀ ++ [a]),
      getD_append_right_of_le _ _ (by omega), hlen1, Nat.add_sub_cancel_left,
      getD_append_left_of_lt _ _ (by omega)]
  rw [hL, hR]

private lemma pushGuardLabels_complete (k : ℕ) (θ₀ : List ℕ)
    (θ θ' : Assignment (k + 1) ℕ) (d : ℕ)
    (hθ : restrictAssign θ = fun i : Fin k => θ₀.getD i.1 0)
    (hθ' : restrictAssign θ' = fun i : Fin k => θ₀.getD i.1 0) :
    ∃ l ∈ pushGuardLabels k θ₀, (regEquivOfLabels (k + 1) l).Satisfies θ d θ' := by
  let base := canonList k θ₀
  let f₀ : Assignment k ℕ := fun i => θ₀.getD i.1 0
  have hbase_len : base.length = k := canonList_length k θ₀
  have hbase_lt : ∀ i : Fin k, base.getD i.1 0 < k := fun i => (canonList_getD_spec k θ₀ i).1
  have hbase_spec : ∀ i j : Fin k, base.getD i.1 0 = base.getD j.1 0 ↔ f₀ i = f₀ j :=
    canonList_eq_iff k θ₀
  obtain ⟨a, ha, h1_lt, h1_spec⟩ :=
    extendLabel_exists f₀ base hbase_len hbase_lt hbase_spec (θ (Fin.last k))
  obtain ⟨b, hb, h2_lt, h2_spec⟩ :=
    extendLabel_exists (extendAssign f₀ (θ (Fin.last k))) (base ++ [a])
      (by simp [hbase_len]) h1_lt h1_spec (θ' (Fin.last k))
  obtain ⟨t, ht, _, h3_spec⟩ :=
    extendLabel_exists (extendAssign (extendAssign f₀ (θ (Fin.last k))) (θ' (Fin.last k)))
      ((base ++ [a]) ++ [b]) (by simp [hbase_len]) h2_lt h2_spec d
  let l := base ++ [a] ++ base ++ [b, t]
  have hmem : l ∈ pushGuardLabels k θ₀ := by
    simp only [pushGuardLabels, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, ha, b, hb, t, ht, rfl⟩
  refine ⟨l, hmem, ?_⟩
  let g : Assignment (k + 3) ℕ :=
    extendAssign (extendAssign (extendAssign f₀ (θ (Fin.last k))) (θ' (Fin.last k))) d
  let idx : RegSym (k + 1) → Fin (k + 3)
    | .left i => if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨k, by omega⟩
    | .right i => if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨k + 1, by omega⟩
    | .top => ⟨k + 2, by omega⟩
  have hidx_eval : ∀ s : RegSym (k + 1), RegSym.eval θ d θ' s = g (idx s) := by
    intro s
    cases s with
    | left i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.eval_left, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte, g]
        change θ (Fin.last k) = extendAssign _ d (Fin.castSucc (Fin.castSucc (Fin.last k)))
        simp
      · simp only [RegSym.eval_left, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, g]
        have hi : θ i'.castSucc = f₀ i' := congrFun hθ i'
        change θ i'.castSucc = extendAssign _ d (Fin.castSucc (Fin.castSucc (Fin.castSucc i')))
        simp [hi]
    | right i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.eval_right, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte, g]
        change θ' (Fin.last k) = extendAssign _ d (Fin.castSucc (Fin.last (k + 1)))
        simp
      · simp only [RegSym.eval_right, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, g]
        have hi : θ' i'.castSucc = f₀ i' := congrFun hθ' i'
        change θ' i'.castSucc = extendAssign _ d (Fin.castSucc (Fin.castSucc (Fin.castSucc i')))
        simp [hi]
    | top =>
      simp only [RegSym.eval_top, idx, g]
      exact (extendAssign_last _ d).symm
  let ls3 := ((base ++ [a]) ++ [b]) ++ [t]
  have hidx_lbl : ∀ s : RegSym (k + 1),
      l.getD (RegSym.equivFin (k + 1) s).1 0 = ls3.getD (idx s).1 0 := by
    intro s
    cases s with
    | left i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.equivFin_left_val, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          l, ls3]
        have hL : (base ++ [a] ++ base ++ [b, t]).getD k 0 = a := by
          rw [List.append_assoc (base ++ [a]), getD_append_left_of_lt _ _ (by simp [hbase_len]),
            getD_append_right_of_le _ _ (by omega), hbase_len, Nat.sub_self]; rfl
        have hR : (((base ++ [a]) ++ [b]) ++ [t]).getD k 0 = a := by
          rw [List.append_assoc (base ++ [a]), getD_append_left_of_lt _ _ (by simp [hbase_len]),
            getD_append_right_of_le _ _ (by omega), hbase_len, Nat.sub_self]; rfl
        rw [hL, hR]
      · simp only [RegSym.equivFin_left_val, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, l, ls3]
        rw [List.append_assoc base, List.append_assoc base,
          getD_append_left_of_lt _ _ (by omega),
          List.append_assoc base, List.append_assoc base,
          getD_append_left_of_lt _ _ (by omega)]
    | right i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.equivFin_right_val, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          l, ls3]
        have hlen1 : (base ++ [a] ++ base).length = 2 * k + 1 := by simp [hbase_len]; omega
        have hlen2 : (base ++ [a]).length = k + 1 := by simp [hbase_len]
        rw [getD_append_right_of_le _ _ (by omega), hlen1,
          List.append_assoc (base ++ [a]), getD_append_right_of_le _ _ (by omega), hlen2]
        have he1 : k + 1 + k - (2 * k + 1) = 0 := by omega
        have he2 : k + 1 - (k + 1) = 0 := by omega
        rw [he1, he2]; rfl
      · simp only [RegSym.equivFin_right_val, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, l, ls3]
        have hlen1 : (base ++ [a]).length = k + 1 := by simp [hbase_len]
        rw [List.append_assoc (base ++ [a]), getD_append_right_of_le _ _ (by omega), hlen1,
          Nat.add_sub_cancel_left, getD_append_left_of_lt _ _ (by omega),
          List.append_assoc base, List.append_assoc base,
          getD_append_left_of_lt _ _ (by omega)]
    | top =>
      simp only [RegSym.equivFin_top_val, idx, l, ls3]
      have hlen1 : (base ++ [a] ++ base).length = 2 * k + 1 := by simp [hbase_len]; omega
      have hlen2 : ((base ++ [a]) ++ [b]).length = k + 2 := by simp [hbase_len]
      rw [getD_append_right_of_le _ _ (by omega), hlen1,
        getD_append_right_of_le _ _ (by omega), hlen2]
      have he1 : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
      have he2 : k + 2 - (k + 2) = 0 := by omega
      rw [he1, he2]; rfl
  rw [RegEquivRel.satisfies_iff]
  intro s₁ s₂
  simp only [regEquivOfLabels_rel, decide_eq_true_eq]
  rw [hidx_lbl s₁, hidx_lbl s₂, hidx_eval s₁, hidx_eval s₂]
  exact h3_spec (idx s₁) (idx s₂)

private lemma liftRuleLabels_sound {k : ℕ} {l l' : List ℕ}
    (hl' : l' ∈ liftRuleLabels k l) :
    GuardRestrictsTo (regEquivOfLabels (k + 1) l') (regEquivOfLabels k l) := by
  simp only [liftRuleLabels, List.mem_flatMap, List.mem_map, List.mem_range] at hl'
  rcases hl' with ⟨a, _, b, _, rfl⟩
  set cl := canonList (2 * k + 1) l
  have hcl_len : cl.length = 2 * k + 1 := canonList_length (2 * k + 1) l
  have htake_len : (cl.take k).length = k := by simp [hcl_len]; omega
  have hrtake_len : ((cl.drop k).take k).length = k := by simp [hcl_len]; omega
  have hget : ∀ s : RegSym k,
      (cl.take k ++ [a] ++ (cl.drop k).take k ++ [b, cl.getD (2 * k) 0]).getD
        (RegSym.equivFin (k + 1) (liftRegSym s)).1 0 =
      cl.getD (RegSym.equivFin k s).1 0 := by
    intro s
    cases s with
    | left i =>
      simp only [liftRegSym_left, RegSym.equivFin_left_val, Fin.val_castSucc]
      rw [List.append_assoc (cl.take k), List.append_assoc (cl.take k),
        getD_append_left_of_lt _ _ (by omega)]
      simp [List.getD, List.getElem?_take_of_lt i.2]
    | right i =>
      simp only [liftRegSym_right, RegSym.equivFin_right_val, Fin.val_castSucc]
      have hlen1 : (cl.take k ++ [a]).length = k + 1 := by simp [htake_len]
      rw [List.append_assoc (cl.take k ++ [a]), getD_append_right_of_le _ _ (by omega), hlen1,
        Nat.add_sub_cancel_left, getD_append_left_of_lt _ _ (by omega)]
      simp [List.getD, List.getElem?_take_of_lt i.2, List.getElem?_drop]
    | top =>
      simp only [liftRegSym_top, RegSym.equivFin_top_val]
      have hlen1 : (cl.take k ++ [a] ++ (cl.drop k).take k).length = 2 * k + 1 := by
        simp [htake_len, hrtake_len]; omega
      rw [getD_append_right_of_le _ _ (by omega), hlen1]
      have he : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
      rw [he]; rfl
  intro s₁ s₂
  simp only [regEquivOfLabels_rel, hget]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact canonList_eq_iff (2 * k + 1) l (RegSym.equivFin k s₁) (RegSym.equivFin k s₂))

private lemma liftRuleLabels_complete (k : ℕ) (l : List ℕ)
    (θ θ' : Assignment (k + 1) ℕ) (d : ℕ)
    (hsat : (regEquivOfLabels k l).Satisfies (restrictAssign θ) d (restrictAssign θ')) :
    ∃ l' ∈ liftRuleLabels k l, (regEquivOfLabels (k + 1) l').Satisfies θ d θ' := by
  let cl := canonList (2 * k + 1) l
  let f₀ : Assignment (2 * k + 1) ℕ :=
    fun j => RegSym.eval (restrictAssign θ) d (restrictAssign θ') ((RegSym.equivFin k).symm j)
  have hcl_len : cl.length = 2 * k + 1 := canonList_length (2 * k + 1) l
  have hcl_lt : ∀ j : Fin (2 * k + 1), cl.getD j.1 0 < 2 * k + 1 :=
    fun j => (canonList_getD_spec (2 * k + 1) l j).1
  have hcl_spec : ∀ i j : Fin (2 * k + 1), cl.getD i.1 0 = cl.getD j.1 0 ↔ f₀ i = f₀ j := by
    intro i j
    rw [canonList_eq_iff (2 * k + 1) l i j]
    have h := (RegEquivRel.satisfies_iff _ _ _ _).mp hsat
      ((RegSym.equivFin k).symm i) ((RegSym.equivFin k).symm j)
    simpa [f₀] using h
  obtain ⟨a, ha, h1_lt, h1_spec⟩ :=
    extendLabel_exists f₀ cl hcl_len hcl_lt hcl_spec (θ (Fin.last k))
  obtain ⟨b, hb, _, h2_spec⟩ :=
    extendLabel_exists (extendAssign f₀ (θ (Fin.last k))) (cl ++ [a])
      (by simp [hcl_len]) h1_lt h1_spec (θ' (Fin.last k))
  let l' := cl.take k ++ [a] ++ (cl.drop k).take k ++ [b, cl.getD (2 * k) 0]
  have hmem : l' ∈ liftRuleLabels k l := by
    simp only [liftRuleLabels, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, ha, b, hb, rfl⟩
  refine ⟨l', hmem, ?_⟩
  let g : Assignment (2 * k + 3) ℕ :=
    extendAssign (extendAssign f₀ (θ (Fin.last k))) (θ' (Fin.last k))
  let idx : RegSym (k + 1) → Fin (2 * k + 3)
    | .left i => if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨2 * k + 1, by omega⟩
    | .right i => if h : i.1 < k then ⟨k + i.1, by omega⟩ else ⟨2 * k + 2, by omega⟩
    | .top => ⟨2 * k, by omega⟩
  have hidx_eval : ∀ s : RegSym (k + 1), RegSym.eval θ d θ' s = g (idx s) := by
    intro s
    cases s with
    | left i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.eval_left, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte, g]
        change θ (Fin.last k) = extendAssign _ _ (Fin.castSucc (Fin.last (2 * k + 1)))
        simp
      · simp only [RegSym.eval_left, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, g]
        have hfe : (⟨i'.1, by omega⟩ : Fin (2 * k + 1)) = RegSym.equivFin k (.left i') :=
          Fin.ext (RegSym.equivFin_left_val k i').symm
        change θ i'.castSucc =
          extendAssign _ _ (Fin.castSucc (Fin.castSucc ⟨i'.1, by omega⟩))
        rw [hfe]
        simp [f₀]
    | right i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.eval_right, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte, g]
        exact (extendAssign_last _ _).symm
      · simp only [RegSym.eval_right, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, g]
        have hfe : (⟨k + i'.1, by omega⟩ : Fin (2 * k + 1)) = RegSym.equivFin k (.right i') :=
          Fin.ext (RegSym.equivFin_right_val k i').symm
        change θ' i'.castSucc =
          extendAssign _ _ (Fin.castSucc (Fin.castSucc ⟨k + i'.1, by omega⟩))
        rw [hfe]
        simp [f₀]
    | top =>
      simp only [RegSym.eval_top, idx, g]
      have hfe : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = RegSym.equivFin k .top :=
        Fin.ext (RegSym.equivFin_top_val k).symm
      change d = extendAssign _ _ (Fin.castSucc (Fin.castSucc ⟨2 * k, by omega⟩))
      rw [hfe]
      simp [f₀]
  let ls2 := (cl ++ [a]) ++ [b]
  have htake_len : (cl.take k).length = k := by simp [hcl_len]; omega
  have hrtake_len : ((cl.drop k).take k).length = k := by simp [hcl_len]; omega
  have hidx_lbl : ∀ s : RegSym (k + 1),
      l'.getD (RegSym.equivFin (k + 1) s).1 0 = ls2.getD (idx s).1 0 := by
    intro s
    cases s with
    | left i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.equivFin_left_val, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          l', ls2]
        have hL : (cl.take k ++ [a] ++ (cl.drop k).take k ++ [b, cl.getD (2 * k) 0]).getD k 0 =
            a := by
          rw [List.append_assoc (cl.take k ++ [a]),
            getD_append_left_of_lt _ _ (by simp [htake_len]),
            getD_append_right_of_le _ _ (by omega), htake_len, Nat.sub_self]; rfl
        have hR : ((cl ++ [a]) ++ [b]).getD (2 * k + 1) 0 = a := by
          rw [getD_append_left_of_lt _ _ (by simp [hcl_len]),
            getD_append_right_of_le _ _ (by omega), hcl_len, Nat.sub_self]; rfl
        rw [hL, hR]
      · simp only [RegSym.equivFin_left_val, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, l', ls2]
        rw [List.append_assoc (cl.take k), List.append_assoc (cl.take k),
          getD_append_left_of_lt _ _ (by omega),
          List.append_assoc cl, getD_append_left_of_lt _ _ (by omega)]
        simp [List.getD, List.getElem?_take_of_lt i'.2]
    | right i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.equivFin_right_val, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          l', ls2]
        have hlen1 : (cl.take k ++ [a] ++ (cl.drop k).take k).length = 2 * k + 1 := by
          simp [htake_len, hrtake_len]; omega
        have hlen2 : (cl ++ [a]).length = 2 * k + 2 := by simp [hcl_len]
        rw [getD_append_right_of_le _ _ (by omega), hlen1,
          getD_append_right_of_le _ _ (by omega), hlen2]
        have he1 : k + 1 + k - (2 * k + 1) = 0 := by omega
        have he2 : 2 * k + 2 - (2 * k + 2) = 0 := by omega
        rw [he1, he2]; rfl
      · simp only [RegSym.equivFin_right_val, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, l', ls2]
        have hlen1 : (cl.take k ++ [a]).length = k + 1 := by simp [htake_len]
        rw [List.append_assoc (cl.take k ++ [a]), getD_append_right_of_le _ _ (by omega), hlen1,
          Nat.add_sub_cancel_left, getD_append_left_of_lt _ _ (by omega),
          List.append_assoc cl, getD_append_left_of_lt _ _ (by omega)]
        simp [List.getD, List.getElem?_take_of_lt i'.2, List.getElem?_drop]
    | top =>
      simp only [RegSym.equivFin_top_val, idx, l', ls2]
      have hlen1 : (cl.take k ++ [a] ++ (cl.drop k).take k).length = 2 * k + 1 := by
        simp [htake_len, hrtake_len]; omega
      rw [getD_append_right_of_le _ _ (by omega), hlen1,
        List.append_assoc cl, getD_append_left_of_lt _ _ (by omega)]
      have he : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
      rw [he]; rfl
  rw [RegEquivRel.satisfies_iff]
  intro s₁ s₂
  simp only [regEquivOfLabels_rel, decide_eq_true_eq]
  rw [hidx_lbl s₁, hidx_lbl s₂, hidx_eval s₁, hidx_eval s₂]
  exact h2_spec (idx s₁) (idx s₂)

private lemma botPopRuleLabels_sound {k : ℕ} {l l' : List ℕ}
    (hl' : l' ∈ botPopRuleLabels k l) :
    IsBotPopGuard (regEquivOfLabels (k + 1) l') (regAssignOfLabels k l) := by
  simp only [botPopRuleLabels, List.mem_flatMap, List.mem_map, List.mem_range] at hl'
  rcases hl' with ⟨a, _, t, _, b, _, rfl⟩
  set cl := canonList k l
  have hcl_len : cl.length = k := canonList_length k l
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simp only [regEquivOfLabels_rel, regAssignOfLabels_rel, RegSym.equivFin_left_val,
      Fin.val_castSucc]
    rw [List.append_assoc cl, List.append_assoc cl,
      getD_append_left_of_lt _ _ (by omega), getD_append_left_of_lt _ _ (by omega)]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]; exact canonList_eq_iff k l i j)
  · simp only [regEquivOfLabels_rel, RegSym.equivFin_right_val, decide_eq_true_eq]
    have hlen1 : (cl ++ [a]).length = k + 1 := by simp [hcl_len]
    have hgetR : ∀ x : Fin (k + 1),
        (cl ++ [a] ++ List.replicate (k + 1) b ++ [t]).getD (k + 1 + x.1) 0 = b := by
      intro x
      rw [List.append_assoc (cl ++ [a]), getD_append_right_of_le _ _ (by omega), hlen1,
        Nat.add_sub_cancel_left, getD_append_left_of_lt _ _ (by simp [x.2]),
        getD_replicate_of_lt _ _ _ x.2]
    rw [hgetR i, hgetR j]

private lemma botPopRuleLabels_complete (k : ℕ) (l : List ℕ)
    (θ θ' : Assignment (k + 1) ℕ) (d : ℕ)
    (hsat : (regAssignOfLabels k l).Satisfies (restrictAssign θ))
    (hconst : ∀ i j : Fin (k + 1), θ' i = θ' j) :
    ∃ l' ∈ botPopRuleLabels k l, (regEquivOfLabels (k + 1) l').Satisfies θ d θ' := by
  let cl := canonList k l
  let f₀ : Assignment k ℕ := restrictAssign θ
  have hcl_len : cl.length = k := canonList_length k l
  have hcl_lt : ∀ i : Fin k, cl.getD i.1 0 < k := fun i => (canonList_getD_spec k l i).1
  have hcl_spec : ∀ i j : Fin k, cl.getD i.1 0 = cl.getD j.1 0 ↔ f₀ i = f₀ j := by
    intro i j
    rw [canonList_eq_iff k l i j]
    simpa [f₀] using (RegAssignRel.satisfies_iff _ _).mp hsat i j
  let vR : ℕ := θ' ⟨0, Nat.zero_lt_succ k⟩
  obtain ⟨a, ha, h1_lt, h1_spec⟩ :=
    extendLabel_exists f₀ cl hcl_len hcl_lt hcl_spec (θ (Fin.last k))
  obtain ⟨t, ht, h2_lt, h2_spec⟩ :=
    extendLabel_exists (extendAssign f₀ (θ (Fin.last k))) (cl ++ [a])
      (by simp [hcl_len]) h1_lt h1_spec d
  obtain ⟨b, hb, _, h3_spec⟩ :=
    extendLabel_exists (extendAssign (extendAssign f₀ (θ (Fin.last k))) d)
      ((cl ++ [a]) ++ [t]) (by simp [hcl_len]) h2_lt h2_spec vR
  let l' := cl ++ [a] ++ List.replicate (k + 1) b ++ [t]
  have hmem : l' ∈ botPopRuleLabels k l := by
    simp only [botPopRuleLabels, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, ha, t, ht, b, hb, rfl⟩
  refine ⟨l', hmem, ?_⟩
  let g : Assignment (k + 3) ℕ :=
    extendAssign (extendAssign (extendAssign f₀ (θ (Fin.last k))) d) vR
  let idx : RegSym (k + 1) → Fin (k + 3)
    | .left i => if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨k, by omega⟩
    | .right _ => ⟨k + 2, by omega⟩
    | .top => ⟨k + 1, by omega⟩
  have hidx_eval : ∀ s : RegSym (k + 1), RegSym.eval θ d θ' s = g (idx s) := by
    intro s
    cases s with
    | left i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.eval_left, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte, g]
        change θ (Fin.last k) = extendAssign _ vR (Fin.castSucc (Fin.castSucc (Fin.last k)))
        simp
      · simp only [RegSym.eval_left, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, g]
        change θ i'.castSucc =
          extendAssign _ vR (Fin.castSucc (Fin.castSucc (Fin.castSucc i')))
        simp [f₀]
    | right i =>
      simp only [RegSym.eval_right, idx, g]
      rw [hconst i ⟨0, Nat.zero_lt_succ k⟩]
      exact (extendAssign_last _ vR).symm
    | top =>
      simp only [RegSym.eval_top, idx, g]
      change d = extendAssign _ vR (Fin.castSucc (Fin.last (k + 1)))
      simp
  let ls3 := ((cl ++ [a]) ++ [t]) ++ [b]
  have hidx_lbl : ∀ s : RegSym (k + 1),
      l'.getD (RegSym.equivFin (k + 1) s).1 0 = ls3.getD (idx s).1 0 := by
    intro s
    cases s with
    | left i =>
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [RegSym.equivFin_left_val, idx, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          l', ls3]
        have hL : (cl ++ [a] ++ List.replicate (k + 1) b ++ [t]).getD k 0 = a := by
          rw [List.append_assoc (cl ++ [a]), getD_append_left_of_lt _ _ (by simp [hcl_len]),
            getD_append_right_of_le _ _ (by omega), hcl_len, Nat.sub_self]; rfl
        have hR : (((cl ++ [a]) ++ [t]) ++ [b]).getD k 0 = a := by
          rw [List.append_assoc (cl ++ [a]), getD_append_left_of_lt _ _ (by simp [hcl_len]),
            getD_append_right_of_le _ _ (by omega), hcl_len, Nat.sub_self]; rfl
        rw [hL, hR]
      · simp only [RegSym.equivFin_left_val, idx, Fin.val_castSucc, i'.2, ↓reduceDIte, l', ls3]
        rw [List.append_assoc cl, List.append_assoc cl, getD_append_left_of_lt _ _ (by omega),
          List.append_assoc cl, List.append_assoc cl, getD_append_left_of_lt _ _ (by omega)]
    | right i =>
      simp only [RegSym.equivFin_right_val, idx, l', ls3]
      have hlen1 : (cl ++ [a]).length = k + 1 := by simp [hcl_len]
      have hlen2 : ((cl ++ [a]) ++ [t]).length = k + 2 := by simp [hcl_len]
      rw [List.append_assoc (cl ++ [a]), getD_append_right_of_le _ _ (by omega), hlen1,
        Nat.add_sub_cancel_left, getD_append_left_of_lt _ _ (by simp [i.2]),
        getD_replicate_of_lt _ _ _ i.2,
        getD_append_right_of_le _ _ (by omega), hlen2, Nat.sub_self]
      rfl
    | top =>
      simp only [RegSym.equivFin_top_val, idx, l', ls3]
      have hlen1 : (cl ++ [a] ++ List.replicate (k + 1) b).length = 2 * k + 2 := by
        simp [hcl_len]; omega
      have hlen2 : (cl ++ [a]).length = k + 1 := by simp [hcl_len]
      rw [getD_append_right_of_le _ _ (by omega), hlen1,
        List.append_assoc (cl ++ [a]), getD_append_right_of_le _ _ (by omega), hlen2]
      have he1 : 2 * (k + 1) - (2 * k + 2) = 0 := by omega
      have he2 : k + 1 - (k + 1) = 0 := by omega
      rw [he1, he2]; rfl
  rw [RegEquivRel.satisfies_iff]
  intro s₁ s₂
  simp only [regEquivOfLabels_rel, decide_eq_true_eq]
  rw [hidx_lbl s₁, hidx_lbl s₂, hidx_eval s₁, hidx_eval s₂]
  exact h3_spec (idx s₁) (idx s₂)

/-! ### Concrete many-one reduction `raInstToRPDSModelCheck` and Theorem 1 -/

/-- Build the concrete `(inst.k + 1)`-RA recognizer for atom `0` in `raInstToRPDSModelCheck`. -/
@[expose] def raInstToAtomRA (inst : FinRAInstance) : FinRegAtomRA :=
  let N := inst.numStates
  let k := inst.k
  let liftedRules : List (ℕ × List ℕ × ℕ) :=
    inst.rules.flatMap fun (p, l, q) =>
      if p < N ∧ q < N then
        (liftRuleLabels k l).flatMap fun l' =>
          (if p = inst.startState then [(0, l', 1 + q)] else []) ++ [(1 + p, l', 1 + q)]
      else []
  let botRules : List (ℕ × List ℕ × ℕ) :=
    inst.acceptConds.flatMap fun (p, l) =>
      if p < N then
        (botPopRuleLabels k l).flatMap fun l' =>
          (if p = inst.startState then [(0, l', 1 + N)] else []) ++ [(1 + p, l', 1 + N)]
      else []
  { atom := 0
    numExtStates := N + 1
    acceptConds := [(1 + N, List.replicate (k + 1) 0)]
    rules := liftedRules ++ botRules }

/-- Polynomial-size primitive recursive reduction from `RAUniversalityProblem` to
`RPDSModelCheckProblem` (`main.tex:841-876`). -/
@[expose] def raInstToRPDSModelCheck (inst : FinRAInstance) : FinRPDSModelCheckInstance :=
  let k := inst.k
  let rpdsRules := (pushGuardLabels k inst.startAssign).map fun l => (0, l, 0, 2, k)
  let startA := (List.range k).map (fun i => inst.startAssign.getD i 0) ++ [0]
  let isInit := decide (inst.startState < inst.numStates ∧ inst.startState ∈ inst.initStates)
  { k := k + 1
    numStates := 1
    rules := rpdsRules
    valAutomata := if isInit then [raInstToAtomRA inst] else []
    formulaCode := encodeLTL (LTLFormula.always (.atom 0))
    startState := 0
    startAssign := startA
    startStack := [0] }

private lemma concreteAtomRA_language_iff (inst : FinRAInstance)
    (hstart : inst.startState < inst.numStates)
    (hinit : inst.startState ∈ inst.initStates)
    (θ'₀ : Assignment (inst.k + 1) ℕ) (w : List ℕ) :
    (⟨Sum.inl 0, θ'₀, w ++ [0]⟩ :
        RPDSConfig (inst.k + 1) (Fin 1 ⊕ Fin (inst.numStates + 1)) ℕ) ∈
          ((raInstToAtomRA inst).toRA (inst.k + 1) 1).language ↔
      (⟨⟨inst.startState, hstart⟩, restrictAssign θ'₀, w⟩ :
        RPDSConfig inst.k (Fin inst.numStates) ℕ) ∈ inst.toRA.language := by
  let N := inst.numStates
  let k := inst.k
  let q₀ : Fin N := ⟨inst.startState, hstart⟩
  let A_abs := univReductionRA inst.toRA q₀
  let A_con : RA (k + 1) (Fin 1 ⊕ Fin (N + 1)) := (raInstToAtomRA inst).toRA (k + 1) 1
  let e : (Fin 1 ⊕ Fin (N + 1)) ≃ (Unit ⊕ (Fin N ⊕ Unit)) :=
    { toFun := fun
        | .inl _ => .inl ()
        | .inr s => if h : s.1 < N then .inr (.inl ⟨s.1, h⟩) else .inr (.inr ())
      invFun := fun
        | .inl _ => .inl 0
        | .inr (.inl q) => .inr ⟨q.1, by omega⟩
        | .inr (.inr _) => .inr ⟨N, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl p => fin_cases p; rfl
        | inr s =>
          by_cases h : s.1 < N
          · simp [h]
          · have hs : s.1 = N := by omega
            simp [Fin.ext_iff, hs]
      right_inv := fun x => by
        rcases x with ⟨⟩ | (q | ⟨⟩)
        · rfl
        · simp [q.2]
        · simp }
  let mapCfg : RPDSConfig (k + 1) (Fin 1 ⊕ Fin (N + 1)) ℕ →
      RPDSConfig (k + 1) (Unit ⊕ (Fin N ⊕ Unit)) ℕ :=
    fun c => ⟨e c.state, c.assign, c.stack⟩
  have hmap_inj : Function.Injective mapCfg := by
    intro c₁ c₂ h
    cases c₁; cases c₂
    simp only [mapCfg, RPDSConfig.mk.injEq] at h
    exact RPDSConfig.ext (e.injective h.1) h.2.1 h.2.2
  have he_zero : ∀ s : Fin 1 ⊕ Fin (N + 1), FinRegAtomRA.stateIdx s = 0 → e s = Sum.inl () := by
    intro s hs
    cases s with
    | inl _ => rfl
    | inr x => simp at hs
  have he_sim : ∀ (s : Fin 1 ⊕ Fin (N + 1)) (m : ℕ) (hm : m < N),
      FinRegAtomRA.stateIdx s = 1 + m → e s = Sum.inr (Sum.inl ⟨m, hm⟩) := by
    intro s m hm hs
    cases s with
    | inl x => simp at hs; fin_cases x; omega
    | inr x =>
      simp only [FinRegAtomRA.stateIdx_inr] at hs
      have hx : x.1 = m := by omega
      simp [e, hx, hm]
  have he_sink : ∀ s : Fin 1 ⊕ Fin (N + 1),
      FinRegAtomRA.stateIdx s = 1 + N → e s = Sum.inr (Sum.inr ()) := by
    intro s hs
    cases s with
    | inl x => simp at hs; fin_cases x; omega
    | inr x =>
      simp only [FinRegAtomRA.stateIdx_inr] at hs
      have hx : x.1 = N := by omega
      simp [e, hx]
  have hacc_iff : ∀ c, A_con.Accepting c ↔ A_abs.Accepting (mapCfg c) := by
    intro c
    rw [RA.accepting_iff, RA.accepting_iff]
    simp only [A_con, A_abs, mem_univReductionRA_accept_iff, mapCfg]
    constructor
    · rintro ⟨hstk, ψ, ⟨l, hl, rfl⟩, hsat⟩
      simp only [raInstToAtomRA, List.mem_singleton, Prod.mk.injEq] at hl
      rcases hl with ⟨hidx, rfl⟩
      refine ⟨hstk, allEqAssignRel (k + 1), ⟨he_sink c.state hidx, rfl⟩, ?_⟩
      rw [RegAssignRel.satisfies_iff]
      intro i j
      have hij := (RegAssignRel.satisfies_iff _ _).mp hsat i j
      simp only [regAssignOfLabels_rel, decide_eq_true_eq,
        getD_replicate_of_lt _ _ _ i.2, getD_replicate_of_lt _ _ _ j.2] at hij
      simpa using hij
    · rintro ⟨hstk, ψ, ⟨he_s, rfl⟩, hsat⟩
      have hidx : FinRegAtomRA.stateIdx c.state = 1 + N := by
        have hc : c.state = Sum.inr ⟨N, Nat.lt_succ_self N⟩ := e.injective (by simp [e, he_s])
        rw [hc]; rfl
      refine ⟨hstk, regAssignOfLabels (k + 1) (List.replicate (k + 1) 0),
        ⟨List.replicate (k + 1) 0, by simp [raInstToAtomRA, hidx, N, k], rfl⟩, ?_⟩
      rw [RegAssignRel.satisfies_iff]
      intro i j
      simpa [getD_replicate_of_lt _ _ _ i.2, getD_replicate_of_lt _ _ _ j.2] using
        (RegAssignRel.satisfies_iff _ _).mp hsat i j
  have hstep_iff : ∀ c₁ c₂, A_con.Step c₁ c₂ ↔ A_abs.Step (mapCfg c₁) (mapCfg c₂) := by
    intro c₁ c₂
    rw [RA.step_iff, RA.step_iff]
    constructor
    · rintro ⟨s₁, s₂, φ', θ₁, θ₂, d, u, rfl, rfl, hmem, hsat⟩
      refine ⟨e s₁, e s₂, φ', θ₁, θ₂, d, u, rfl, rfl, ?_, hsat⟩
      rcases hmem with ⟨l', hmem', rfl⟩
      simp only [raInstToAtomRA, List.mem_append, List.mem_flatMap] at hmem'
      rcases hmem' with ⟨⟨p, l, q⟩, hpq_mem, hbranch⟩ | ⟨⟨p, l⟩, hp_mem, hbranch⟩
      · by_cases hpq_lt : p < inst.numStates ∧ q < inst.numStates
        · obtain ⟨hpN, hqN⟩ := hpq_lt
          simp only [hpN, hqN, and_self, ↓reduceIte, List.mem_flatMap] at hbranch
          obtain ⟨l'', hl'', hedge⟩ := hbranch
          have hruleA : ⟨⟨p, hpN⟩, regEquivOfLabels k l, ⟨q, hqN⟩⟩ ∈ inst.toRA.rules :=
            ⟨l, hpq_mem, rfl⟩
          have hres : GuardRestrictsTo (regEquivOfLabels (k + 1) l'') (regEquivOfLabels k l) :=
            liftRuleLabels_sound hl''
          rcases List.mem_append.mp hedge with hinit_e | hsim_e
          · by_cases hp0 : p = inst.startState
            · simp only [hp0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hinit_e
              rcases hinit_e with ⟨hs1, rfl, hs2⟩
              have hq0_rule : ⟨q₀, regEquivOfLabels k l, ⟨q, hqN⟩⟩ ∈ inst.toRA.rules := by
                have hpeq : (⟨p, hpN⟩ : Fin N) = q₀ := Fin.ext hp0
                rwa [← hpeq]
              exact Or.inl ⟨⟨q, hqN⟩, regEquivOfLabels k l, hinit,
                he_zero s₁ hs1, he_sim s₂ q hqN hs2, hq0_rule, hres⟩
            · simp only [hp0, ↓reduceIte, List.not_mem_nil] at hinit_e
          · simp only [List.mem_singleton, Prod.mk.injEq] at hsim_e
            rcases hsim_e with ⟨hs1, rfl, hs2⟩
            exact Or.inr (Or.inl ⟨⟨p, hpN⟩, ⟨q, hqN⟩, regEquivOfLabels k l,
              he_sim s₁ p hpN hs1, he_sim s₂ q hqN hs2, hruleA, hres⟩)
        · simp only [hpq_lt, ↓reduceIte, List.not_mem_nil] at hbranch
      · by_cases hpN : p < inst.numStates
        · simp only [hpN, ↓reduceIte, List.mem_flatMap] at hbranch
          obtain ⟨l'', hl'', hedge⟩ := hbranch
          have haccA : (⟨p, hpN⟩, regAssignOfLabels k l) ∈ inst.toRA.accept :=
            ⟨l, hp_mem, rfl⟩
          have hbot : IsBotPopGuard (regEquivOfLabels (k + 1) l'') (regAssignOfLabels k l) :=
            botPopRuleLabels_sound hl''
          rcases List.mem_append.mp hedge with hinit_e | hsim_e
          · by_cases hp0 : p = inst.startState
            · simp only [hp0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hinit_e
              rcases hinit_e with ⟨hs1, rfl, hs2⟩
              have hq0_acc : (q₀, regAssignOfLabels k l) ∈ inst.toRA.accept := by
                have hpeq : (⟨p, hpN⟩ : Fin N) = q₀ := Fin.ext hp0
                rwa [← hpeq]
              exact Or.inr (Or.inr (Or.inl ⟨regAssignOfLabels k l, hinit,
                he_zero s₁ hs1, he_sink s₂ hs2, hq0_acc, hbot⟩))
            · simp only [hp0, ↓reduceIte, List.not_mem_nil] at hinit_e
          · simp only [List.mem_singleton, Prod.mk.injEq] at hsim_e
            rcases hsim_e with ⟨hs1, rfl, hs2⟩
            exact Or.inr (Or.inr (Or.inr ⟨⟨p, hpN⟩, regAssignOfLabels k l,
              he_sim s₁ p hpN hs1, he_sink s₂ hs2, haccA, hbot⟩))
        · simp only [hpN, ↓reduceIte, List.not_mem_nil] at hbranch
    · rintro ⟨a₁, a₂, φ', θ₁, θ₂, d, u, h1, h2, hmem, hsat⟩
      cases c₁ with | mk s₁ θ₁' stk₁ =>
      cases c₂ with | mk s₂ θ₂' stk₂ =>
      simp only [mapCfg, RPDSConfig.mk.injEq] at h1 h2
      rcases h1 with ⟨ha1, rfl, rfl⟩
      rcases h2 with ⟨ha2, rfl, rfl⟩
      subst ha1; subst ha2
      have hidx_init : ∀ s : Fin 1 ⊕ Fin (N + 1), e s = Sum.inl () →
          FinRegAtomRA.stateIdx (numExtStates := (raInstToAtomRA inst).numExtStates) s = 0 := by
        intro s h
        have : s = Sum.inl 0 := e.injective (by rw [h]; rfl)
        rw [this]; rfl
      have hidx_sim : ∀ (s : Fin 1 ⊕ Fin (N + 1)) (m : Fin N),
          e s = Sum.inr (Sum.inl m) →
            FinRegAtomRA.stateIdx (numExtStates := (raInstToAtomRA inst).numExtStates) s =
              1 + m.1 := by
        intro s m h
        have : s = Sum.inr ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := e.injective (by rw [h]; simp [e, m.2])
        rw [this]; rfl
      have hidx_sink : ∀ s : Fin 1 ⊕ Fin (N + 1), e s = Sum.inr (Sum.inr ()) →
          FinRegAtomRA.stateIdx (numExtStates := (raInstToAtomRA inst).numExtStates) s =
            1 + N := by
        intro s h
        have : s = Sum.inr ⟨N, Nat.lt_succ_self N⟩ := e.injective (by rw [h]; simp [e])
        rw [this]; rfl
      have hmk_lift : ∀ l : List ℕ, GuardRestrictsTo φ' (regEquivOfLabels k l) →
          ∃ l' ∈ liftRuleLabels k l,
            (regEquivOfLabels (k + 1) l').Satisfies θ₁' d θ₂' := fun l hres =>
        liftRuleLabels_complete k l θ₁' θ₂' d ((RegEquivRel.satisfies_iff _ _ _ _).mpr fun x y => by
          rw [← hres x y]
          simpa only [eval_liftRegSym] using
            (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (liftRegSym x) (liftRegSym y))
      have hmk_bot : ∀ l : List ℕ, IsBotPopGuard φ' (regAssignOfLabels k l) →
          ∃ l' ∈ botPopRuleLabels k l,
            (regEquivOfLabels (k + 1) l').Satisfies θ₁' d θ₂' := fun l hbot =>
        botPopRuleLabels_complete k l θ₁' θ₂' d
          ((RegAssignRel.satisfies_iff _ _).mpr fun i j => by
            rw [← hbot.1 i j]
            exact (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (.left i.castSucc) (.left j.castSucc))
          (fun i j => ((RegEquivRel.satisfies_iff _ _ _ _).mp hsat (.right i) (.right j)).mp
            (hbot.2 i j))
      rcases hmem with ⟨q, φ, _, he1, he2, hArule, hres⟩ |
        ⟨p, q, φ, he1, he2, hArule, hres⟩ |
        ⟨ψ, _, he1, he2, hAacc, hbot⟩ |
        ⟨p, ψ, he1, he2, hAacc, hbot⟩
      · obtain ⟨l, hl_mem, rfl⟩ := hArule
        obtain ⟨l', hl'_mem, hl'_sat⟩ := hmk_lift l hres
        refine ⟨s₁, s₂, regEquivOfLabels (k + 1) l', θ₁', θ₂', d, stk₂, rfl, rfl,
          ⟨l', ?_, rfl⟩, hl'_sat⟩
        dsimp only
        rw [hidx_init s₁ he1, hidx_sim s₂ q he2]
        simp only [raInstToAtomRA, List.mem_append, List.mem_flatMap]
        left
        refine ⟨(q₀.1, l, q.1), hl_mem, ?_⟩
        simp only [q₀, hstart, q.2, and_self, ↓reduceIte, List.mem_flatMap]
        exact ⟨l', hl'_mem, by simp⟩
      · obtain ⟨l, hl_mem, rfl⟩ := hArule
        obtain ⟨l', hl'_mem, hl'_sat⟩ := hmk_lift l hres
        refine ⟨s₁, s₂, regEquivOfLabels (k + 1) l', θ₁', θ₂', d, stk₂, rfl, rfl,
          ⟨l', ?_, rfl⟩, hl'_sat⟩
        dsimp only
        rw [hidx_sim s₁ p he1, hidx_sim s₂ q he2]
        simp only [raInstToAtomRA, List.mem_append, List.mem_flatMap]
        left
        refine ⟨(p.1, l, q.1), hl_mem, ?_⟩
        simp only [p.2, q.2, and_self, ↓reduceIte, List.mem_flatMap]
        exact ⟨l', hl'_mem, by simp⟩
      · obtain ⟨l, hl_mem, rfl⟩ := hAacc
        obtain ⟨l', hl'_mem, hl'_sat⟩ := hmk_bot l hbot
        refine ⟨s₁, s₂, regEquivOfLabels (k + 1) l', θ₁', θ₂', d, stk₂, rfl, rfl,
          ⟨l', ?_, rfl⟩, hl'_sat⟩
        dsimp only
        rw [hidx_init s₁ he1, hidx_sink s₂ he2]
        simp only [raInstToAtomRA, List.mem_append, List.mem_flatMap]
        right
        refine ⟨(q₀.1, l), hl_mem, ?_⟩
        simp only [q₀, hstart, ↓reduceIte, List.mem_flatMap]
        exact ⟨l', hl'_mem, by simp [N]⟩
      · obtain ⟨l, hl_mem, rfl⟩ := hAacc
        obtain ⟨l', hl'_mem, hl'_sat⟩ := hmk_bot l hbot
        refine ⟨s₁, s₂, regEquivOfLabels (k + 1) l', θ₁', θ₂', d, stk₂, rfl, rfl,
          ⟨l', ?_, rfl⟩, hl'_sat⟩
        dsimp only
        rw [hidx_sim s₁ p he1, hidx_sink s₂ he2]
        simp only [raInstToAtomRA, List.mem_append, List.mem_flatMap]
        right
        refine ⟨(p.1, l), hl_mem, ?_⟩
        simp only [p.2, ↓reduceIte, List.mem_flatMap]
        exact ⟨l', hl'_mem, by simp [N]⟩
  have hsteps_iff : ∀ c₁ c₂, A_con.Steps c₁ c₂ ↔ A_abs.Steps (mapCfg c₁) (mapCfg c₂) := by
    intro c₁ c₂
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hstep_iff _ _).mp hstep)
    · intro h
      have hgen : ∀ a₁ a₂, A_abs.Steps a₁ a₂ →
          ∀ x y, mapCfg x = a₁ → mapCfg y = a₂ → A_con.Steps x y := by
        intro a₁ a₂ hs
        induction hs with
        | refl =>
          intro x y hx hy
          have : x = y := hmap_inj (hx.trans hy.symm)
          rw [this]
        | @tail b c _ hstep ih =>
          intro x y hx hy
          let z : RPDSConfig (k + 1) (Fin 1 ⊕ Fin (N + 1)) ℕ :=
            ⟨e.symm b.state, b.assign, b.stack⟩
          have hz : mapCfg z = b := by cases b; simp [mapCfg, z]
          exact Relation.ReflTransGen.tail (ih x z hx hz)
            ((hstep_iff z y).mpr (by rw [hz, hy]; exact hstep))
      exact hgen _ _ h c₁ c₂ rfl rfl
  rw [← univReductionRA_language_iff inst.toRA q₀ θ'₀ 0 w]
  change (⟨Sum.inl 0, θ'₀, w ++ [0]⟩ : RPDSConfig (k + 1) (Fin 1 ⊕ Fin (N + 1)) ℕ) ∈
      A_con.language ↔
    (⟨Sum.inl (), θ'₀, w ++ [0]⟩ : RPDSConfig (k + 1) (Unit ⊕ (Fin N ⊕ Unit)) ℕ) ∈
      A_abs.language
  rw [RA.mem_language_iff, RA.mem_language_iff]
  have hi1 : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin (N + 1)) ∈ A_con.init := ⟨0, rfl⟩
  have hi2 : (Sum.inl () : Unit ⊕ (Fin N ⊕ Unit)) ∈ A_abs.init := ⟨(), rfl⟩
  simp only [hi1, hi2, true_and]
  constructor
  · rintro ⟨c', hst, hac⟩
    exact ⟨mapCfg c', (hsteps_iff _ _).mp hst, (hacc_iff c').mp hac⟩
  · rintro ⟨c'', hst, hac⟩
    let c' : RPDSConfig (k + 1) (Fin 1 ⊕ Fin (N + 1)) ℕ :=
      ⟨e.symm c''.state, c''.assign, c''.stack⟩
    have hc' : mapCfg c' = c'' := by cases c''; simp [mapCfg, c']
    exact ⟨c', (hsteps_iff _ _).mpr (by rw [hc']; exact hst),
      (hacc_iff c').mpr (by rw [hc']; exact hac)⟩

/-- Exact reduction equivalence for concrete instances:
`RAUniversalityProblem inst ↔ RPDSModelCheckProblem (raInstToRPDSModelCheck inst)`. -/
theorem raUniversality_iff_rpdsModelCheck_inst (inst : FinRAInstance) :
    RAUniversalityProblem inst ↔ RPDSModelCheckProblem (raInstToRPDSModelCheck inst) := by
  let M : FinRPDSModelCheckInstance := raInstToRPDSModelCheck inst
  have hMk : M.k = inst.k + 1 := rfl
  have hMN : M.numStates = 1 := rfl
  have hstart_lt : M.startState < M.numStates := by simp [M, raInstToRPDSModelCheck]
  have hformula : M.toFormula = LTLFormula.always (.atom 0) :=
    decodeLTL_encodeLTL (LTLFormula.always (.atom 0))
  have hstart_rest : restrictAssign (k := inst.k) M.toStartAssign = inst.toStartAssign := by
    funext i
    simp only [restrictAssign_apply, FinRPDSModelCheckInstance.toStartAssign_apply,
      FinRAInstance.toStartAssign_apply, M, raInstToRPDSModelCheck, Fin.val_castSucc]
    rw [getD_append_left_of_lt _ _ (by simp [i.2])]
    have hi : i.1 < ((List.range inst.k).map (fun j => inst.startAssign.getD j 0)).length := by
      simp [i.2]
    rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp
  have hstep_of_rest : ∀ (θ θ' : Assignment (inst.k + 1) ℕ) (stk stk' : List ℕ),
      restrictAssign θ = inst.toStartAssign →
      ((raInstToRPDSModelCheck inst).toRPDS.Step ⟨(0 : Fin 1), θ, stk⟩ ⟨(0 : Fin 1), θ', stk'⟩ ↔
        (univReductionRPDS inst.k).Step ⟨(), θ, stk⟩ ⟨(), θ', stk'⟩) := by
    intro θ θ' stk stk' hθ
    rw [univReductionRPDS_step_iff]
    constructor
    · intro h
      cases h with
      | mk hrule hsat =>
        rcases hrule with ⟨l, tag, j, hmem, rfl, hcmd⟩
        simp only [raInstToRPDSModelCheck, List.mem_map, Prod.mk.injEq] at hmem
        rcases hmem with ⟨l', hl', _, rfl, _, rfl, rfl⟩
        change FinRPDSModelCheckInstance.decodeCmd (inst.k + 1) (0 + 2) inst.k = _ at hcmd
        simp only [FinRPDSModelCheckInstance.decodeCmd_add_two, Nat.lt_succ_self,
          ↓reduceDIte] at hcmd
        cases hcmd
        refine ⟨θ, θ', _, _, rfl, rfl, ?_⟩
        funext i
        have hpres := pushGuardLabels_sound hl' i
        have hiff := (RegEquivRel.satisfies_iff _ _ _ _).mp hsat
          (.left i.castSucc) (.right i.castSucc)
        exact (hiff.mp hpres).symm
    · rintro ⟨θ₁, θ₂, d, u, h1, h2, hrest⟩
      rcases RPDSConfig.mk.inj h1 with ⟨_, rfl, rfl⟩
      rcases RPDSConfig.mk.inj h2 with ⟨_, rfl, rfl⟩
      have hθ' : restrictAssign θ' = inst.toStartAssign := hrest.trans hθ
      obtain ⟨l, hl_mem, hsat⟩ := pushGuardLabels_complete inst.k inst.startAssign θ θ' d hθ hθ'
      refine RPDS.Step.mk (φ := regEquivOfLabels (inst.k + 1) l)
        (com := .push (Fin.last inst.k)) ?_ hsat
      refine ⟨l, 2, inst.k, ?_, rfl, ?_⟩
      · simp only [raInstToRPDSModelCheck, List.mem_map]
        exact ⟨l, hl_mem, rfl⟩
      · change FinRPDSModelCheckInstance.decodeCmd (inst.k + 1) (0 + 2) inst.k = _
        simp only [FinRPDSModelCheckInstance.decodeCmd_add_two, Nat.lt_succ_self, ↓reduceDIte]
        rfl
  have hrun_iff : ∀ ρ : ωSequence (RPDSConfig (inst.k + 1) Unit ℕ),
      ρ 0 = ⟨(), (raInstToRPDSModelCheck inst).toStartAssign, [0]⟩ →
      ((raInstToRPDSModelCheck inst).toRPDS.IsRun
          (ρ.map fun c => ⟨(0 : Fin 1), c.assign, c.stack⟩) ↔
        (univReductionRPDS inst.k).IsRun ρ) := by
    intro ρ h0
    rw [RPDS.isRun_iff, RPDS.isRun_iff]
    constructor
    · intro hrunM
      have hinv : ∀ n, restrictAssign (ρ n).assign = inst.toStartAssign ∧
          (univReductionRPDS inst.k).Step (ρ n) (ρ (n + 1)) := by
        intro n
        induction n with
        | zero =>
          have hrest0 : restrictAssign (ρ 0).assign = inst.toStartAssign := by
            rw [h0]; exact hstart_rest
          have hst0 : (raInstToRPDSModelCheck inst).toRPDS.Step
              ⟨(0 : Fin 1), (ρ 0).assign, (ρ 0).stack⟩
              ⟨(0 : Fin 1), (ρ 1).assign, (ρ 1).stack⟩ := hrunM 0
          exact ⟨hrest0, (hstep_of_rest _ _ _ _ hrest0).mp hst0⟩
        | succ m ih =>
          have hst_m := ih.2
          rw [univReductionRPDS_step_iff] at hst_m
          rcases hst_m with ⟨θa, θb, d, u, h1, h2, hrest_m⟩
          have hrest_a : restrictAssign θa = inst.toStartAssign := by
            have := ih.1; rw [h1] at this; exact this
          have hrest_s : restrictAssign (ρ (m + 1)).assign = inst.toStartAssign := by
            rw [h2]; exact hrest_m.trans hrest_a
          have hst_s : (raInstToRPDSModelCheck inst).toRPDS.Step
              ⟨(0 : Fin 1), (ρ (m + 1)).assign, (ρ (m + 1)).stack⟩
              ⟨(0 : Fin 1), (ρ (m + 2)).assign, (ρ (m + 2)).stack⟩ := hrunM (m + 1)
          exact ⟨hrest_s, (hstep_of_rest _ _ _ _ hrest_s).mp hst_s⟩
      exact fun n => (hinv n).2
    · intro hrunU n
      have hrunU' : (univReductionRPDS inst.k).IsRun ρ := (RPDS.isRun_iff _ _).mpr hrunU
      obtain ⟨w, θ', hρn, hrest⟩ :=
        univReductionRPDS_run_form (raInstToRPDSModelCheck inst).toStartAssign 0 hrunU' h0 n
      have hrest_n : restrictAssign (ρ n).assign = inst.toStartAssign := by
        rw [hρn]; exact hrest.trans hstart_rest
      exact (hstep_of_rest _ _ _ _ hrest_n).mpr (hrunU n)
  by_cases hvalid : inst.startState < inst.numStates ∧ inst.startState ∈ inst.initStates
  · rcases hvalid with ⟨hstart, hinit⟩
    have hval_iff : ∀ (θ' : Assignment (inst.k + 1) ℕ) (w : List ℕ),
        (0 ∈ (raInstToRPDSModelCheck inst).toValuation ⟨(0 : Fin 1), θ', w ++ [0]⟩) ↔
          (⟨⟨inst.startState, hstart⟩, restrictAssign θ', w⟩ :
            RPDSConfig inst.k (Fin inst.numStates) ℕ) ∈ inst.toRA.language := by
      intro θ' w
      have hfind : (raInstToRPDSModelCheck inst).valAutomata.find? (fun r => decide (r.atom = 0)) =
          some (raInstToAtomRA inst) := by
        simp [raInstToRPDSModelCheck, hstart, hinit, raInstToAtomRA]
      change 0 ∈ (raInstToRPDSModelCheck inst).toValuation ⟨(0 : Fin 1), θ', w ++ [0]⟩ ↔ _
      rw [FinRPDSModelCheckInstance.mem_toValuation_iff, hfind]
      exact concreteAtomRA_language_iff inst hstart hinit θ' w
    constructor
    · rintro ⟨_, huniv⟩
      refine ⟨hstart_lt, ?_⟩
      rw [RPDS.satisfiesLTL_iff, hformula]
      intro ρM hrunM hinitM
      rw [LTLFormula.satisfies_always_atom_iff]
      intro j
      let ρU : ωSequence (RPDSConfig (inst.k + 1) Unit ℕ) :=
        ρM.map fun c => ⟨(), c.assign, c.stack⟩
      have hmap_eq : (ρU.map fun c => ⟨(0 : Fin 1), c.assign, c.stack⟩) = ρM := by
        apply DFunLike.ext
        intro n
        change RPDSConfig.mk (0 : Fin 1) (ρM n).assign (ρM n).stack = ρM n
        rcases h : ρM n with ⟨p, θ, stk⟩
        fin_cases p
        rfl
      have hρU0 : ρU 0 = ⟨(), (raInstToRPDSModelCheck inst).toStartAssign, [0]⟩ := by
        change RPDSConfig.mk () (ρM 0).assign (ρM 0).stack = _
        rw [hinitM]
        rfl
      have hrunU : (univReductionRPDS inst.k).IsRun ρU :=
        (hrun_iff ρU hρU0).mp (by rwa [hmap_eq])
      obtain ⟨w, θ', hρUj, hrest⟩ :=
        univReductionRPDS_run_form (raInstToRPDSModelCheck inst).toStartAssign 0 hrunU hρU0 j
      have hρMj : ρM j = ⟨(0 : Fin 1), θ', w ++ [0]⟩ := by
        rw [← hmap_eq]
        change RPDSConfig.mk (0 : Fin 1) (ρU j).assign (ρU j).stack = _
        rw [hρUj]; rfl
      change 0 ∈ (raInstToRPDSModelCheck inst).toValuation (ρM j)
      rw [hρMj, hval_iff, hrest, hstart_rest]
      exact huniv w
    · rintro ⟨_, hmc⟩
      refine ⟨hstart, fun w => ?_⟩
      obtain ⟨ρU, hrunU, hρU0, θ', hρUw, hrest⟩ :=
        univReductionRPDS_exists_run_visiting (raInstToRPDSModelCheck inst).toStartAssign 0 w
      let ρM : ωSequence (RPDSConfig (inst.k + 1) (Fin 1) ℕ) :=
        ρU.map fun c => ⟨(0 : Fin 1), c.assign, c.stack⟩
      have hrunM : (raInstToRPDSModelCheck inst).toRPDS.IsRun ρM := (hrun_iff ρU hρU0).mpr hrunU
      have hinitM : ρM 0 = ⟨⟨(raInstToRPDSModelCheck inst).startState, hstart_lt⟩,
          (raInstToRPDSModelCheck inst).toStartAssign,
          (raInstToRPDSModelCheck inst).startStack⟩ := by
        change RPDSConfig.mk (0 : Fin 1) (ρU 0).assign (ρU 0).stack = _
        rw [hρU0]; rfl
      have hsat : 0 ∈ (raInstToRPDSModelCheck inst).toValuation (ρM w.length) :=
        (LTLFormula.satisfies_always_atom_iff
            (ρM.map (raInstToRPDSModelCheck inst).toValuation) 0).mp
          (by rw [← hformula]; exact (RPDS.satisfiesLTL_iff _ _ _ _).mp hmc ρM hrunM hinitM)
          w.length
      have hρMw : ρM w.length =
          (⟨(0 : Fin 1), θ', w ++ [0]⟩ : RPDSConfig (inst.k + 1) (Fin 1) ℕ) := by
        change RPDSConfig.mk (0 : Fin 1) (ρU w.length).assign (ρU w.length).stack = _
        rw [hρUw]
      have hsat' : 0 ∈ (raInstToRPDSModelCheck inst).toValuation
          ⟨(0 : Fin 1), θ', w ++ [0]⟩ := by
        exact hρMw ▸ hsat
      have hlang := (hval_iff θ' w).mp hsat'
      rwa [hrest, hstart_rest] at hlang
  · constructor
    · rintro ⟨hstart, huniv⟩
      have hinit : inst.startState ∈ inst.initStates := ((RA.mem_language_iff _ _).mp (huniv [])).1
      exact False.elim (hvalid ⟨hstart, hinit⟩)
    · rintro ⟨_, hmc⟩
      obtain ⟨ρU, hrunU, hρU0, _, _, _⟩ :=
        univReductionRPDS_exists_run_visiting (raInstToRPDSModelCheck inst).toStartAssign 0 []
      let ρM : ωSequence (RPDSConfig (inst.k + 1) (Fin 1) ℕ) :=
        ρU.map fun c => ⟨(0 : Fin 1), c.assign, c.stack⟩
      have hrunM : (raInstToRPDSModelCheck inst).toRPDS.IsRun ρM := (hrun_iff ρU hρU0).mpr hrunU
      have hinitM : ρM 0 = ⟨⟨(raInstToRPDSModelCheck inst).startState, hstart_lt⟩,
          (raInstToRPDSModelCheck inst).toStartAssign,
          (raInstToRPDSModelCheck inst).startStack⟩ := by
        change RPDSConfig.mk (0 : Fin 1) (ρU 0).assign (ρU 0).stack = _
        rw [hρU0]; rfl
      have hsat := (LTLFormula.satisfies_always_atom_iff
          (ρM.map (raInstToRPDSModelCheck inst).toValuation) 0).mp
        (by rw [← hformula]; exact (RPDS.satisfiesLTL_iff _ _ _ _).mp hmc ρM hrunM hinitM) 0
      change 0 ∈ (raInstToRPDSModelCheck inst).toValuation (ρM 0) at hsat
      have hdec : decide (inst.startState < inst.numStates ∧ inst.startState ∈ inst.initStates) =
          false := decide_eq_false hvalid
      have hsat' :=
        (FinRPDSModelCheckInstance.mem_toValuation_iff (raInstToRPDSModelCheck inst) (ρM 0) 0).mp
          hsat
      simp [raInstToRPDSModelCheck, hdec] at hsat'

/-! ### Primitive recursiveness of `raInstToRPDSModelCheck` and Theorem 1 -/

private lemma primrec_canonList : Primrec₂ canonList := by
  have hfold : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) => maxMatch p.1 p.2 i) := by
    have hstep : Primrec₂ (fun (q : (ℕ × List ℕ) × ℕ) (aj : ℕ × ℕ) =>
        if q.1.2.getD aj.2 0 = q.1.2.getD q.2 0 then aj.2 else aj.1) :=
      Primrec.ite
        (Primrec.eq.comp
          ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd))
          ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd)
    exact Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const 0) hstep
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) hfold

private lemma primrec_pushGuardLabels : Primrec₂ pushGuardLabels := by
  have hbase : Primrec (fun p : ℕ × List ℕ => canonList p.1 p.2) := primrec_canonList
  have hinner : Primrec₂ (fun (q : ((ℕ × List ℕ) × ℕ) × ℕ) (t : ℕ) =>
      canonList q.1.1.1 q.1.1.2 ++ [q.1.2] ++ canonList q.1.1.1 q.1.1.2 ++ [q.2, t]) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (hbase.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const [])))
        (hbase.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  have hmid : Primrec₂ (fun (q : (ℕ × List ℕ) × ℕ) (b : ℕ) =>
      (List.range (q.1.1 + 3)).map fun t =>
        canonList q.1.1 q.1.2 ++ [q.2] ++ canonList q.1.1 q.1.2 ++ [b, t]) :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 3)))
      hinner
  have houter : Primrec₂ (fun (p : ℕ × List ℕ) (a : ℕ) =>
      (List.range (p.1 + 2)).flatMap fun b =>
        (List.range (p.1 + 3)).map fun t =>
          canonList p.1 p.2 ++ [a] ++ canonList p.1 p.2 ++ [b, t]) :=
    Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)))
      hmid
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
    houter

private lemma primrec_list_take : Primrec₂ (fun (n : ℕ) (l : List ℕ) => l.take n) := by
  have hg : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) => p.2.getD i 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have h := Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
        Primrec.fst (Primrec.list_length.comp Primrec.snd)))
    hg
  refine h.of_eq fun ⟨n, l⟩ => ?_
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take]; split_ifs <;> omega
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    have hi_l : i < l.length := by simp at hi₁; split_ifs at hi₁ <;> omega
    simp [List.getD, List.getElem?_eq_getElem hi_l]

private lemma primrec_list_drop : Primrec₂ (fun (n : ℕ) (l : List ℕ) => l.drop n) := by
  have hg : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) => p.2.getD (p.1 + i) 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have h := Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst))
    hg
  refine h.of_eq fun ⟨n, l⟩ => ?_
  apply List.ext_getElem
  · simp [List.length_drop]
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    have hi_l : n + i < l.length := by simp at hi₁; omega
    simp [List.getD, List.getElem?_eq_getElem hi_l]

private lemma primrec_list_replicate : Primrec₂ (fun (n x : ℕ) => List.replicate n x) := by
  have hg : Primrec₂ (fun (p : ℕ × ℕ) (_ : ℕ) => p.2) := Primrec.snd.comp Primrec.fst
  have h := Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg
  refine h.of_eq fun ⟨n, x⟩ => ?_
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private lemma primrec_liftRuleLabels : Primrec₂ liftRuleLabels := by
  have hcl : Primrec (fun p : ℕ × List ℕ => canonList (2 * p.1 + 1) p.2) :=
    primrec_canonList.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1))
      Primrec.snd
  have hlL : Primrec (fun p : ℕ × List ℕ => (canonList (2 * p.1 + 1) p.2).take p.1) :=
    primrec_list_take.comp Primrec.fst hcl
  have hlR : Primrec (fun p : ℕ × List ℕ => ((canonList (2 * p.1 + 1) p.2).drop p.1).take p.1) :=
    primrec_list_take.comp Primrec.fst (primrec_list_drop.comp Primrec.fst hcl)
  have hlT : Primrec (fun p : ℕ × List ℕ => (canonList (2 * p.1 + 1) p.2).getD (2 * p.1) 0) :=
    (Primrec.list_getD 0).comp hcl (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
  have hinner : Primrec₂ (fun (q : (ℕ × List ℕ) × ℕ) (b : ℕ) =>
      (canonList (2 * q.1.1 + 1) q.1.2).take q.1.1 ++ [q.2] ++
        ((canonList (2 * q.1.1 + 1) q.1.2).drop q.1.1).take q.1.1 ++
        [b, (canonList (2 * q.1.1 + 1) q.1.2).getD (2 * q.1.1) 0]) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (hlL.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])))
        (hlR.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.list_cons.comp (hlT.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const [])))
  have houter : Primrec₂ (fun (p : ℕ × List ℕ) (a : ℕ) =>
      (List.range (2 * p.1 + 3)).map fun b =>
        (canonList (2 * p.1 + 1) p.2).take p.1 ++ [a] ++
          ((canonList (2 * p.1 + 1) p.2).drop p.1).take p.1 ++
          [b, (canonList (2 * p.1 + 1) p.2).getD (2 * p.1) 0]) :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
          (Primrec.const 3)))
      hinner
  exact Primrec.list_flatMap
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 2)))
    houter

private lemma primrec_botPopRuleLabels : Primrec₂ botPopRuleLabels := by
  have hcl : Primrec (fun p : ℕ × List ℕ => canonList p.1 p.2) := primrec_canonList
  have hinner : Primrec₂ (fun (q : ((ℕ × List ℕ) × ℕ) × ℕ) (b : ℕ) =>
      canonList q.1.1.1 q.1.1.2 ++ [q.1.2] ++ List.replicate (q.1.1.1 + 1) b ++ [q.2]) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (hcl.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const [])))
        (primrec_list_replicate.comp
          (Primrec.nat_add.comp
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.const 1))
          Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const []))
  have hmid : Primrec₂ (fun (q : (ℕ × List ℕ) × ℕ) (t : ℕ) =>
      (List.range (q.1.1 + 3)).map fun b =>
        canonList q.1.1 q.1.2 ++ [q.2] ++ List.replicate (q.1.1 + 1) b ++ [t]) :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 3)))
      hinner
  have houter : Primrec₂ (fun (p : ℕ × List ℕ) (a : ℕ) =>
      (List.range (p.1 + 2)).flatMap fun t =>
        (List.range (p.1 + 3)).map fun b =>
          canonList p.1 p.2 ++ [a] ++ List.replicate (p.1 + 1) b ++ [t]) :=
    Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)))
      hmid
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
    houter

private lemma primrec_mem_list_nat : PrimrecRel (fun (x : ℕ) (l : List ℕ) => x ∈ l) := by
  have hstep : Primrec₂ (fun (p : ℕ × List ℕ) (ay : ℕ × ℕ) =>
      if ay.2 = p.1 then 1 else ay.1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.const 1) (Primrec.fst.comp Primrec.snd)
  have hfold : Primrec (fun p : ℕ × List ℕ =>
      p.2.foldl (fun acc y => if y = p.1 then 1 else acc) 0) :=
    Primrec.list_foldl Primrec.snd (Primrec.const 0) hstep
  have hpred : PrimrecPred (fun p : ℕ × List ℕ =>
      p.2.foldl (fun acc y => if y = p.1 then 1 else acc) 0 = 1) :=
    Primrec.eq.comp hfold (Primrec.const 1)
  refine hpred.of_eq fun ⟨x, l⟩ => ?_
  have hiff : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a y => if y = x then 1 else a) acc = 1) ↔ (x ∈ l ∨ acc = 1) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y tl ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      split_ifs with hy
      · subst hy; simp
      · constructor
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((rfl | h) | h)
          · exact False.elim (hy rfl)
          · exact Or.inl h
          · exact Or.inr h
  simpa using hiff l 0

/-- The many-one reduction `raInstToRPDSModelCheck` is primitive recursive. -/
theorem primrec_raInstToRPDSModelCheck : Primrec raInstToRPDSModelCheck := by
  have hT : Primrec FinRAInstance.equivTuple := Primrec.of_equiv
  have hk : Primrec (fun a : FinRAInstance => a.k) := Primrec.fst.comp hT
  have hN : Primrec (fun a : FinRAInstance => a.numStates) :=
    Primrec.fst.comp (Primrec.snd.comp hT)
  have hinit : Primrec (fun a : FinRAInstance => a.initStates) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hT))
  have hacc : Primrec (fun a : FinRAInstance => a.acceptConds) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hT)))
  have hrules : Primrec (fun a : FinRAInstance => a.rules) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hT))))
  have hst : Primrec (fun a : FinRAInstance => a.startState) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hT)))))
  have hassign : Primrec (fun a : FinRAInstance => a.startAssign) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hT)))))
  have hrpdsRules : Primrec (fun a : FinRAInstance =>
      (pushGuardLabels a.k a.startAssign).map fun l => (0, l, 0, 2, a.k)) :=
    Primrec.list_map (primrec_pushGuardLabels.comp hk hassign) <|
      Primrec₂.pair.comp (Primrec.const 0) <|
        Primrec₂.pair.comp Primrec.snd <|
          Primrec₂.pair.comp (Primrec.const 0) <|
            Primrec₂.pair.comp (Primrec.const 2) (hk.comp Primrec.fst)
  have hstartA : Primrec (fun a : FinRAInstance =>
      (List.range a.k).map (fun i => a.startAssign.getD i 0) ++ [0]) :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp hk)
        ((Primrec.list_getD 0).comp (hassign.comp Primrec.fst) Primrec.snd))
      (Primrec.const [0])
  have hlif : Primrec (fun a : FinRAInstance =>
      a.rules.flatMap fun (p, l, q) =>
        if p < a.numStates ∧ q < a.numStates then
          (liftRuleLabels a.k l).flatMap fun l' =>
            (if p = a.startState then [(0, l', 1 + q)] else []) ++ [(1 + p, l', 1 + q)]
        else []) := by
    have h1 : Primrec₂ (fun (z : FinRAInstance × (ℕ × List ℕ × ℕ)) (l' : List ℕ) =>
        (if z.2.1 = z.1.startState then [(0, l', 1 + z.2.2.2)] else []) ++
          [(1 + z.2.1, l', 1 + z.2.2.2)]) :=
      Primrec.list_append.comp
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (hst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp
            (Primrec₂.pair.comp (Primrec.const 0) <|
              Primrec₂.pair.comp Primrec.snd <|
                Primrec.nat_add.comp (Primrec.const 1)
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.const []))
          (Primrec.const []))
        (Primrec.list_cons.comp
          (Primrec₂.pair.comp
            (Primrec.nat_add.comp (Primrec.const 1)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) <|
            Primrec₂.pair.comp Primrec.snd <|
              Primrec.nat_add.comp (Primrec.const 1)
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.const []))
    exact Primrec.list_flatMap hrules <|
      Primrec.ite
        (PrimrecPred.and
          (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hN.comp Primrec.fst))
          (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (hN.comp Primrec.fst)))
        (Primrec.list_flatMap
          (primrec_liftRuleLabels.comp (hk.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          h1)
        (Primrec.const [])
  have hbot : Primrec (fun a : FinRAInstance =>
      a.acceptConds.flatMap fun (p, l) =>
        if p < a.numStates then
          (botPopRuleLabels a.k l).flatMap fun l' =>
            (if p = a.startState then [(0, l', 1 + a.numStates)] else []) ++
              [(1 + p, l', 1 + a.numStates)]
        else []) := by
    have h1 : Primrec₂ (fun (z : FinRAInstance × (ℕ × List ℕ)) (l' : List ℕ) =>
        (if z.2.1 = z.1.startState then [(0, l', 1 + z.1.numStates)] else []) ++
          [(1 + z.2.1, l', 1 + z.1.numStates)]) :=
      Primrec.list_append.comp
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (hst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp
            (Primrec₂.pair.comp (Primrec.const 0) <|
              Primrec₂.pair.comp Primrec.snd <|
                Primrec.nat_add.comp (Primrec.const 1) (hN.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.const []))
          (Primrec.const []))
        (Primrec.list_cons.comp
          (Primrec₂.pair.comp
            (Primrec.nat_add.comp (Primrec.const 1)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) <|
            Primrec₂.pair.comp Primrec.snd <|
              Primrec.nat_add.comp (Primrec.const 1) (hN.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const []))
    exact Primrec.list_flatMap hacc <|
      Primrec.ite
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hN.comp Primrec.fst))
        (Primrec.list_flatMap
          (primrec_botPopRuleLabels.comp (hk.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          h1)
        (Primrec.const [])
  have hatomRA : Primrec raInstToAtomRA := by
    have htuple : Primrec (fun a : FinRAInstance => FinRegAtomRA.equivTuple (raInstToAtomRA a)) :=
      Primrec₂.pair.comp (Primrec.const 0) <|
        Primrec₂.pair.comp (Primrec.nat_add.comp hN (Primrec.const 1)) <|
          Primrec₂.pair.comp
            (Primrec.list_cons.comp
              (Primrec₂.pair.comp (Primrec.nat_add.comp (Primrec.const 1) hN)
                (primrec_list_replicate.comp (Primrec.nat_add.comp hk (Primrec.const 1))
                  (Primrec.const 0)))
              (Primrec.const []))
            (Primrec.list_append.comp hlif hbot)
    exact (Primrec.of_equiv_symm (e := FinRegAtomRA.equivTuple)).comp htuple
  have hval : Primrec (fun a : FinRAInstance =>
      if decide (a.startState < a.numStates ∧ a.startState ∈ a.initStates) then
        [raInstToAtomRA a]
      else []) := by
    have hpred : PrimrecPred (fun a : FinRAInstance =>
        a.startState < a.numStates ∧ a.startState ∈ a.initStates) :=
      PrimrecPred.and (Primrec.nat_lt.comp hst hN) (primrec_mem_list_nat.comp hst hinit)
    refine (Primrec.ite hpred
      (Primrec.list_cons.comp hatomRA (Primrec.const [])) (Primrec.const [])).of_eq fun a => ?_
    by_cases h : a.startState < a.numStates ∧ a.startState ∈ a.initStates <;> simp [h]
  have htuple : Primrec (fun a : FinRAInstance =>
      FinRPDSModelCheckInstance.equivTuple (raInstToRPDSModelCheck a)) :=
    Primrec₂.pair.comp (Primrec.nat_add.comp hk (Primrec.const 1)) <|
      Primrec₂.pair.comp (Primrec.const 1) <|
        Primrec₂.pair.comp hrpdsRules <|
          Primrec₂.pair.comp hval <|
            Primrec₂.pair.comp (Primrec.const (encodeLTL (LTLFormula.always (.atom 0)))) <|
              Primrec₂.pair.comp (Primrec.const 0) <|
                Primrec₂.pair.comp hstartA (Primrec.const [0])
  exact (Primrec.of_equiv_symm (e := FinRPDSModelCheckInstance.equivTuple)).comp htuple

/-- **Theorem 1** (`th:undecidable`, `main.tex:829-832`): The LTL model checking problem with
regular valuations for general (non-fresh) register pushdown systems is undecidable.
Proved unconditionally under standard Lean axioms by primitive recursive many-one reduction from
`RAUniversalityProblem` (`not_computablePred_raUniversality`). -/
theorem not_computablePred_rpdsModelCheck : ¬ ComputablePred RPDSModelCheckProblem := by
  intro hcomp
  have hred : RAUniversalityProblem ≤₀ RPDSModelCheckProblem :=
    ⟨raInstToRPDSModelCheck, primrec_raInstToRPDSModelCheck.to_comp,
      raUniversality_iff_rpdsModelCheck_inst⟩
  exact not_computablePred_raUniversality (hcomp.computable_of_manyOneReducible hred)

end Papers.arxiv_2203_11826
