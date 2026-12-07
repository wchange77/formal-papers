module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.ZeroSumGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Variable Fate Tracking and Initial-Valuation Invariance for `FinNBT`

This module provides the single-run variable fate-tracking machinery used to decide functionality
of copyless nondeterministic Büchi transducers (`FinNBT`) in `Functionality.lean`:

1. `FateState`, `fateStepBool`, and `FateInv`: tracks which variables contribute strictly before
   a target output position `p` (`bef : Fin x → Bool`) and which variable currently holds the
   target output letter `b_tgt` (`tgt : Option (Fin x)`), recording the exact count `Δ` of
   output literals committed before `p` at each copyless variable update.
2. `fateStep_sound` and `fateStep_complete`: exact soundness and completeness of `fateStepBool`
   with respect to `FateInv` on copyless updates.
3. `runVal_from_unbounded_iff`: proves that for any copyless sequence of updates `us`, unbounded
   output-variable length starting from an arbitrary initial valuation `α₀` is equivalent to
   unbounded output-variable length starting from `Valuation.empty`.

## Main definitions
- `Papers.arxiv_1910_09072.FateState`: variable fate state `(bef, tgt)`.
- `Papers.arxiv_1910_09072.fateStepBool`: computable one-step fate transition relation.
- `Papers.arxiv_1910_09072.FateInv`: semantic prefix-length invariant for fate tracking.

## Main results
- `Papers.arxiv_1910_09072.fateStep_sound`
- `Papers.arxiv_1910_09072.fateStep_complete`
- `Papers.arxiv_1910_09072.runVal_from_unbounded_iff`
-/

namespace Papers.arxiv_1910_09072

open Cslib

public section

/-! ### Fate Tracking for Single Runs of `FinNBT` -/

/-- Variable fate state `(bef, tgt)` relative to a target output position `p`:
`bef v = true` means variable `v` contributes strictly before `p`; `tgt = some x` means variable
`x` currently holds the target letter `b_tgt`. -/
abbrev FateState (x : ℕ) : Type :=
  (Fin x → Bool) × Option (Fin x)

/-- Count of output-alphabet literals `Sum.inr _` in an update right-hand side. -/
@[expose] def litCount {X B : Type*} (w : List (X ⊕ B)) : ℕ :=
  w.countP Sum.isRight

/-- Explicit computable equivalence for `Option (Fin x)`. -/
@[expose] def optFinEquiv (x : ℕ) : Option (Fin x) ≃ Fin (x + 1) where
  toFun o := match o with
    | none => ⟨0, Nat.succ_pos _⟩
    | some v => ⟨v.val + 1, by omega⟩
  invFun k := if h : k.val = 0 then none else some ⟨k.val - 1, by omega⟩
  left_inv o := by cases o <;> simp
  right_inv k := by
    cases hk : k.val with
    | zero => exact Fin.ext (by simp [hk])
    | succ m => exact Fin.ext (by simp [hk])

/-- Explicit computable equivalence for `FateState x`. -/
@[expose] def fateStateEquiv (x : ℕ) : FateState x ≃ Fin (2 ^ x * (x + 1)) :=
  ((finFunBoolEquiv x).prodCongr (optFinEquiv x)).trans finProdFinEquiv

/-- Total literal count over all variables `y` with `bef' y = true`. -/
@[expose] def sumBefLits {x b : ℕ} (u : VarUpdate (Fin x) (Fin b)) (bef' : Fin x → Bool) : ℕ :=
  (List.finRange x).foldl (fun acc y => if bef' y then acc + litCount (u y) else acc) 0

/-- One-step fate-tracking transition predicate for update `u` and target letter `b_tgt`, recording
the exact number `Δ` of literals newly committed strictly before the target position. -/
@[expose] def fateStepBool {x b : ℕ} (u : VarUpdate (Fin x) (Fin b)) (b_tgt : Fin b)
    (st st' : FateState x) (Δ : ℕ) : Bool :=
  let (bef, tgt) := st
  let (bef', tgt') := st'
  match tgt' with
  | none =>
      decide (tgt = none) &&
      ((List.finRange x).all fun v =>
        bef v == (List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)) &&
      decide (Δ = sumBefLits u bef')
  | some yStar =>
      !bef' yStar &&
      (List.finRange (u yStar).length).any fun k =>
        let left := (u yStar).take k.val
        let mid := (u yStar)[k]
        ((decide (tgt = none) && decide (mid = Sum.inr b_tgt)) ||
          (match tgt with
           | none => false
           | some xStar => decide (mid = Sum.inl xStar))) &&
        ((List.finRange x).all fun v =>
          bef v == (left.any (· == Sum.inl v) ||
            (List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v))) &&
        decide (Δ = litCount left + sumBefLits u bef')

/-- Upper bound on the total symbol length across all variable RHSs in any transition of `T`. -/
@[expose] def maxTransLits {a b : ℕ} (T : FinNBT a b) : ℕ :=
  T.trans.foldl (fun m tr =>
    max m ((List.finRange T.numVars).foldl (fun acc y => acc + (tr.2.2.1 y).length) 0)) 0

/-- Semantic invariant linking a valuation `α`, fate state `(bef, tgt)`, and accumulated prefix
length `P` before the target letter `b_tgt`. -/
@[expose] def FateInv {x b : ℕ} (α : Valuation (Fin x) (Fin b)) (b_tgt : Fin b)
    (st : FateState x) (P : ℕ) : Prop :=
  match st.2 with
  | none =>
      P = ∑ v ∈ Finset.univ.filter (fun v => st.1 v = true), (α v).length
  | some xStar =>
      st.1 xStar = false ∧
      ∃ L R : List (Fin b), α xStar = L ++ b_tgt :: R ∧
        P = L.length + ∑ v ∈ Finset.univ.filter (fun v => st.1 v = true), (α v).length

theorem fateInv_none_iff {x b : ℕ} (α : Valuation (Fin x) (Fin b)) (b_tgt : Fin b)
    (bef : Fin x → Bool) (P : ℕ) :
    FateInv α b_tgt (bef, none) P ↔
      P = ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length := Iff.rfl

theorem fateInv_some_iff {x b : ℕ} (α : Valuation (Fin x) (Fin b)) (b_tgt : Fin b)
    (bef : Fin x → Bool) (xStar : Fin x) (P : ℕ) :
    FateInv α b_tgt (bef, some xStar) P ↔
      bef xStar = false ∧
      ∃ L R : List (Fin b), α xStar = L ++ b_tgt :: R ∧
        P = L.length + ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length := Iff.rfl

private theorem litCount_append {X B : Type*} (w₁ w₂ : List (X ⊕ B)) :
    litCount (w₁ ++ w₂) = litCount w₁ + litCount w₂ := by
  simp [litCount, List.countP_append]

private theorem litCount_le_length {X B : Type*} (w : List (X ⊕ B)) :
    litCount w ≤ w.length :=
  List.countP_le_length

/-- Folding addition over a mapped list equals `init + (l.map f).sum`. -/
theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem sumBefLits_eq_sum {x b : ℕ} (u : VarUpdate (Fin x) (Fin b)) (bef' : Fin x → Bool) :
    sumBefLits u bef' =
      ∑ y ∈ Finset.univ.filter (fun y => bef' y = true), litCount (u y) := by
  have h1 : ∀ (l : List (Fin x)) (init : ℕ),
      l.foldl (fun acc y => if bef' y then acc + litCount (u y) else acc) init =
        init + (l.map fun y => if bef' y then litCount (u y) else 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases bef' hd
      · simp [ih]
      · simp only [↓reduceIte, ih]; omega
  rw [sumBefLits, h1, Nat.zero_add]
  have hfin : (List.finRange x).map (fun y => if bef' y then litCount (u y) else 0) =
      (List.finRange x).map (fun y => if bef' y = true then litCount (u y) else 0) := by
    congr 1
  rw [hfin, ← Fin.sum_univ_def, Finset.sum_filter]

private theorem evalWord_length_of_noDupVars {x b : ℕ} (α : Valuation (Fin x) (Fin b))
    (w : List (Fin x ⊕ Fin b))
    (hnodup : ∀ (i j : Fin w.length) (v : Fin x),
      w[i] = Sum.inl v → w[j] = Sum.inl v → i = j) :
    (α.evalWord w).length =
      litCount w + ∑ v ∈ Finset.univ.filter (fun v => w.any (· == Sum.inl v) = true),
        (α v).length := by
  induction w with
  | nil => simp [litCount]
  | cons s rest ih =>
    have hnodup_rest : ∀ (i j : Fin rest.length) (v : Fin x),
        rest[i] = Sum.inl v → rest[j] = Sum.inl v → i = j := by
      intro i j v hi hj
      exact Fin.succ_inj.mp (hnodup i.succ j.succ v hi hj)
    have ih' := ih hnodup_rest
    cases s with
    | inr c =>
      have hfilt : Finset.univ.filter (fun v => (Sum.inr c :: rest).any (· == Sum.inl v) = true) =
          Finset.univ.filter (fun v => rest.any (· == Sum.inl v) = true) := by
        ext v; simp
      rw [hfilt]
      simp only [Valuation.evalWord_cons_inr, List.length_cons, litCount, List.countP_cons,
        Sum.isRight_inr, ↓reduceIte]
      simp only [litCount] at ih'
      omega
    | inl v₀ =>
      have hnotmem : rest.any (· == Sum.inl v₀) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        rw [List.any_eq_true] at htrue
        obtain ⟨sym, hmem, hbeq⟩ := htrue
        rw [beq_iff_eq] at hbeq; subst hbeq
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hget⟩ := hmem
        have heq := hnodup ⟨0, by simp⟩ ⟨j + 1, by simp [hj]⟩ v₀ rfl hget
        have hv := congrArg Fin.val heq
        simp at hv
      have hfilt : Finset.univ.filter (fun v => (Sum.inl v₀ :: rest).any (· == Sum.inl v) = true) =
          insert v₀ (Finset.univ.filter (fun v => rest.any (· == Sum.inl v) = true)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.any_cons,
          Bool.or_eq_true, beq_iff_eq, Sum.inl.injEq]
        tauto
      have hv0_not : v₀ ∉ Finset.univ.filter (fun v => rest.any (· == Sum.inl v) = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnotmem]
        exact Bool.false_ne_true
      rw [hfilt, Finset.sum_insert hv0_not]
      simp only [Valuation.evalWord_cons_inl, List.length_append, litCount, List.countP_cons,
        Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      simp only [litCount] at ih'
      omega

private theorem getElem_flatMap_finRange {x b : ℕ} (u : VarUpdate (Fin x) (Fin b))
    (l : List (Fin x)) {i : ℕ} (hi : i < (l.flatMap u).length) :
    ∃ (j : Fin l.length) (k : Fin (u l[j]).length), (l.flatMap u)[i]'hi = (u l[j])[k] ∧
      i = ((l.take j.val).flatMap u).length + k.val := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases hlt : i < (u a).length
    · exact ⟨⟨0, by simp⟩, ⟨i, hlt⟩, by simp [List.getElem_append_left hlt], by simp⟩
    · have hi' : i - (u a).length < (rest.flatMap u).length := by omega
      obtain ⟨j, k, hget, hidx⟩ := ih hi'
      refine ⟨j.succ, k, ?_, ?_⟩
      · simpa [List.getElem_append_right (Nat.not_lt.mp hlt)] using hget
      · simp only [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega

private theorem copyless_eval_sum {x b : ℕ} (u : VarUpdate (Fin x) (Fin b))
    (hcopy : u.IsCopyless) (α : Valuation (Fin x) (Fin b)) (bef' : Fin x → Bool)
    (extra : List (Fin x ⊕ Fin b))
    (hextra : extra = [] ∨ ∃ (yStar : Fin x) (k : Fin (u yStar).length),
      bef' yStar = false ∧ extra = (u yStar).take k.val) :
    let bef : Fin x → Bool := fun v =>
      extra.any (· == Sum.inl v) ||
        (List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)
    (α.evalWord extra).length +
        ∑ y ∈ Finset.univ.filter (fun y => bef' y = true), (α.apply u y).length =
      (litCount extra + sumBefLits u bef') +
        ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length := by
  intro bef
  let ys := (List.finRange x).filter bef'
  have hys_nodup : ys.Nodup := (List.nodup_finRange x).filter _
  let W := extra ++ ys.flatMap u
  have hnodupW : ∀ (i j : Fin W.length) (v : Fin x),
      W[i] = Sum.inl v → W[j] = Sum.inl v → i = j := by
    have hlocate : ∀ (idx : Fin W.length) (v : Fin x), W[idx] = Sum.inl v →
        ∃ (y : Fin x) (k : Fin (u y).length), (u y)[k] = Sum.inl v ∧
          ((idx.val < extra.length ∧ bef' y = false ∧ idx.val = k.val) ∨
           (extra.length ≤ idx.val ∧ bef' y = true ∧
            ∃ (j : Fin ys.length), ys[j] = y ∧
              idx.val = extra.length + ((ys.take j.val).flatMap u).length + k.val)) := by
      intro idx v hv
      by_cases hlt : idx.val < extra.length
      · rcases hextra with rfl | ⟨yStar, k0, hbf, rfl⟩
        · simp at hlt
        · have hkl : idx.val < (u yStar).length := by
            simp only [List.length_take] at hlt; omega
          have hget : (u yStar)[idx.val]'hkl = Sum.inl v := by
            have hv' : ((u yStar).take k0.val ++ ys.flatMap u)[idx.val]'idx.isLt = Sum.inl v := hv
            rw [List.getElem_append_left hlt, List.getElem_take] at hv'
            exact hv'
          exact ⟨yStar, ⟨idx.val, hkl⟩, hget, Or.inl ⟨hlt, hbf, rfl⟩⟩
      · have hle : extra.length ≤ idx.val := Nat.not_lt.mp hlt
        have hlt' : idx.val - extra.length < (ys.flatMap u).length := by
          have := idx.isLt; simp only [W, List.length_append] at this; omega
        have hget1 : (ys.flatMap u)[idx.val - extra.length]'hlt' = Sum.inl v := by
          have hv' : (extra ++ ys.flatMap u)[idx.val]'idx.isLt = Sum.inl v := hv
          rw [List.getElem_append_right hle] at hv'
          exact hv'
        obtain ⟨j, k, hget2, hpos⟩ := getElem_flatMap_finRange u ys hlt'
        have hy_mem : ys[j] ∈ ys := List.getElem_mem j.isLt
        simp only [ys, List.mem_filter, List.mem_finRange, true_and] at hy_mem
        exact ⟨ys[j], k, hget2.symm.trans hget1,
          Or.inr ⟨hle, hy_mem, j, rfl, by omega⟩⟩
    intro i j v hi hj
    obtain ⟨y₁, k₁, hu₁, hloc₁⟩ := hlocate i v hi
    obtain ⟨y₂, k₂, hu₂, hloc₂⟩ := hlocate j v hj
    obtain ⟨hy, hk⟩ := hcopy y₁ y₂ k₁ k₂ v hu₁ hu₂
    subst hy
    rcases hloc₁ with ⟨_, hbf₁, hi_eq⟩ | ⟨_, hbf₁, j₁, hj₁, hi_eq⟩
    · rcases hloc₂ with ⟨_, _, hj_eq⟩ | ⟨_, hbf₂, _⟩
      · exact Fin.ext (by omega)
      · rw [hbf₁] at hbf₂; cases hbf₂
    · rcases hloc₂ with ⟨_, hbf₂, _⟩ | ⟨_, _, j₂, hj₂, hj_eq⟩
      · rw [hbf₁] at hbf₂; cases hbf₂
      · have hj12 : j₁ = j₂ :=
          Fin.ext ((List.Nodup.getElem_inj_iff hys_nodup).mp (hj₁.trans hj₂.symm))
        subst hj12
        exact Fin.ext (by omega)
  have hmain := evalWord_length_of_noDupVars α W hnodupW
  have hW_any : ∀ v : Fin x, W.any (· == Sum.inl v) = bef v := fun v => by
    apply Bool.eq_iff_iff.mpr
    simp only [W, bef, ys, List.any_append, Bool.or_eq_true, List.any_eq_true, List.mem_flatMap,
      List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, ⟨y, hyb, hsy⟩, rfl⟩)
      · exact Or.inl ⟨Sum.inl v, hs, rfl⟩
      · exact Or.inr ⟨y, hyb, Sum.inl v, hsy, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨y, hyb, s, hsy, rfl⟩)
      · exact Or.inl ⟨Sum.inl v, hs, rfl⟩
      · exact Or.inr ⟨Sum.inl v, ⟨y, hyb, hsy⟩, rfl⟩
  have hlen_ys : (α.evalWord (ys.flatMap u)).length =
      ∑ y ∈ Finset.univ.filter (fun y => bef' y = true), (α.apply u y).length := by
    have hflat : ∀ l : List (Fin x),
        (α.evalWord (l.flatMap u)).length = (l.map fun y => (α.apply u y).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih => simp [Valuation.apply_var, ih]
    rw [hflat]
    have hfilt_sum : ∀ l : List (Fin x),
        ((l.filter bef').map fun y => (α.apply u y).length).sum =
          (l.map fun y => if bef' y = true then (α.apply u y).length else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases h : bef' hd <;> simp [ih]
    rw [hfilt_sum, ← Fin.sum_univ_def, Finset.sum_filter]
  have hlit_ys : litCount (ys.flatMap u) = sumBefLits u bef' := by
    rw [sumBefLits_eq_sum]
    have hflat : ∀ l : List (Fin x),
        litCount (l.flatMap u) = (l.map fun y => litCount (u y)).sum := by
      intro l
      induction l with
      | nil => simp [litCount]
      | cons hd tl ih => simp [litCount_append, ih]
    rw [hflat]
    have hfilt_sum : ∀ l : List (Fin x),
        ((l.filter bef').map fun y => litCount (u y)).sum =
          (l.map fun y => if bef' y = true then litCount (u y) else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases h : bef' hd <;> simp [ih]
    rw [hfilt_sum, ← Fin.sum_univ_def, Finset.sum_filter]
  have hfiltW : Finset.univ.filter (fun v => W.any (· == Sum.inl v) = true) =
      Finset.univ.filter (fun v => bef v = true) := by
    ext v; simp [hW_any]
  rw [hfiltW] at hmain
  simp only [W, Valuation.evalWord_append, List.length_append, litCount_append, hlen_ys,
    hlit_ys] at hmain
  exact hmain

/-- Soundness of one-step fate tracking on copyless variable updates. -/
theorem fateStep_sound {x b : ℕ} {u : VarUpdate (Fin x) (Fin b)} (hcopy : u.IsCopyless)
    {α : Valuation (Fin x) (Fin b)} {b_tgt : Fin b} {st st' : FateState x} {P Δ : ℕ}
    (hinv : FateInv α b_tgt st P) (hstep : fateStepBool u b_tgt st st' Δ = true) :
    FateInv (α.apply u) b_tgt st' (P + Δ) := by
  rcases st with ⟨bef, tgt⟩
  rcases st' with ⟨bef', tgt'⟩
  cases tgt' with
  | none =>
    simp only [fateStepBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq] at hstep
    rcases hstep with ⟨⟨rfl, hbef⟩, rfl⟩
    simp only [FateInv] at hinv ⊢
    have hsum := copyless_eval_sum u hcopy α bef' [] (Or.inl rfl)
    simp only [Valuation.evalWord_nil, List.length_nil, Nat.zero_add, litCount, List.countP_nil,
      List.any_nil, Bool.false_or] at hsum
    have hfilt : Finset.univ.filter (fun v =>
        ((List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)) = true) =
        Finset.univ.filter (fun v => bef v = true) := by
      ext v; simp [hbef]
    rw [hfilt] at hsum
    omega
  | some yStar =>
    simp only [fateStepBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.mem_finRange, true_and] at hstep
    rcases hstep with ⟨hby, k, ⟨⟨hmid, hbef⟩, hΔ⟩⟩
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hbef
    simp only [decide_eq_true_eq] at hΔ
    have hsum := copyless_eval_sum u hcopy α bef' ((u yStar).take k.val)
      (Or.inr ⟨yStar, k, hby, rfl⟩)
    dsimp only at hsum
    have hfilt : Finset.univ.filter (fun v =>
        (((u yStar).take k.val).any (· == Sum.inl v) ||
          (List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)) = true) =
        Finset.univ.filter (fun v => bef v = true) := by
      ext v; simp [hbef]
    rw [hfilt] at hsum
    have hsplit_u : u yStar =
        (u yStar).take k.val ++ (u yStar)[k] :: (u yStar).drop (k.val + 1) := by
      conv_lhs => rw [← List.take_append_drop k.val (u yStar)]
      rw [List.drop_eq_getElem_cons k.isLt]
      rfl
    cases tgt with
    | none =>
      simp only [Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hmid
      rcases hmid with ⟨_, hmid_eq⟩
      simp only [FateInv] at hinv ⊢
      refine ⟨hby, α.evalWord ((u yStar).take k.val), α.evalWord ((u yStar).drop (k.val + 1)),
        ?_, by omega⟩
      rw [Valuation.apply_var]
      conv_lhs => rw [hsplit_u, hmid_eq]
      simp
    | some xStar =>
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_or,
        decide_eq_true_eq] at hmid
      simp only [FateInv] at hinv ⊢
      rcases hinv with ⟨_, L, R, hx, hP⟩
      refine ⟨hby, α.evalWord ((u yStar).take k.val) ++ L,
        R ++ α.evalWord ((u yStar).drop (k.val + 1)), ?_, by simp only [List.length_append]; omega⟩
      rw [Valuation.apply_var]
      conv_lhs => rw [hsplit_u, hmid]
      simp [hx, List.append_assoc]

private theorem evalWord_split_at_pos.{u} {X B : Type u} (α : Valuation X B)
    (w : List (X ⊕ B)) (L R : List B) (b_tgt : B)
    (h : α.evalWord w = L ++ b_tgt :: R) :
    ∃ (k : Fin w.length),
      (w[k] = Sum.inr b_tgt ∧ α.evalWord (w.take k.val) = L) ∨
      (∃ (x : X) (L₀ R₀ : List B), w[k] = Sum.inl x ∧ α x = L₀ ++ b_tgt :: R₀ ∧
        L = α.evalWord (w.take k.val) ++ L₀) := by
  induction w generalizing L with
  | nil =>
    simp only [Valuation.evalWord_nil] at h
    have := congrArg List.length h; simp at this
  | cons s rest ih =>
    cases s with
    | inr c =>
      simp only [Valuation.evalWord_cons_inr] at h
      cases L with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact ⟨⟨0, by simp⟩, Or.inl ⟨by simp [h.1], rfl⟩⟩
      | cons l L' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨k, hk⟩ := ih L' h.2
        refine ⟨k.succ, ?_⟩
        rcases hk with ⟨hmid, hleft⟩ | ⟨x, L₀, R₀, hmid, hx, hleft⟩
        · exact Or.inl ⟨hmid, by simp [h.1, hleft]⟩
        · exact Or.inr ⟨x, L₀, R₀, hmid, hx, by simp [h.1, hleft]⟩
    | inl x =>
      simp only [Valuation.evalWord_cons_inl] at h
      by_cases hlt : L.length < (α x).length
      · have htake : L = (α x).take L.length := by
          have := congrArg (List.take L.length) h
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_left] at this
          exact this.symm
        have hget : (α x)[L.length]'hlt = b_tgt := by
          have := congrArg (fun l => l[L.length]?) h
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
            List.getElem?_append_right le_rfl, Nat.sub_self] at this
          simpa using this
        refine ⟨⟨0, by simp⟩, Or.inr ⟨x, L, (α x).drop (L.length + 1), rfl, ?_, by simp⟩⟩
        conv_lhs => rw [← List.take_append_drop L.length (α x), ← htake,
          List.drop_eq_getElem_cons hlt, hget]
      · have hle : (α x).length ≤ L.length := Nat.not_lt.mp hlt
        have hdrop : α.evalWord rest = L.drop (α x).length ++ b_tgt :: R := by
          have := congrArg (List.drop (α x).length) h
          rw [List.drop_left, List.drop_append_of_le_length hle] at this
          exact this
        have hpref : α x = L.take (α x).length := by
          have := congrArg (List.take (α x).length) h
          rw [List.take_left, List.take_append_of_le_length hle] at this
          exact this
        obtain ⟨k, hk⟩ := ih (L.drop (α x).length) hdrop
        refine ⟨k.succ, ?_⟩
        rcases hk with ⟨hmid, hleft⟩ | ⟨x', L₀, R₀, hmid, hx', hleft⟩
        · refine Or.inl ⟨hmid, ?_⟩
          rw [Fin.val_succ, List.take_succ_cons, Valuation.evalWord_cons_inl, hleft]
          conv_lhs => arg 1; rw [hpref]
          exact List.take_append_drop _ L
        · refine Or.inr ⟨x', L₀, R₀, hmid, hx', ?_⟩
          rw [Fin.val_succ, List.take_succ_cons, Valuation.evalWord_cons_inl,
            List.append_assoc, ← hleft]
          conv_rhs => arg 1; rw [hpref]
          exact (List.take_append_drop _ L).symm

/-- Completeness of backward one-step fate tracking on copyless variable updates. -/
theorem fateStep_complete {x b : ℕ} {u : VarUpdate (Fin x) (Fin b)} (hcopy : u.IsCopyless)
    {α : Valuation (Fin x) (Fin b)} {b_tgt : Fin b} {st' : FateState x} {P' : ℕ}
    (hinv' : FateInv (α.apply u) b_tgt st' P') :
    ∃ (st : FateState x) (P Δ : ℕ),
      fateStepBool u b_tgt st st' Δ = true ∧ FateInv α b_tgt st P ∧ P' = P + Δ ∧
      Δ ≤ (List.finRange x).foldl (fun acc y => acc + (u y).length) 0 := by
  rcases st' with ⟨bef', tgt'⟩
  have hsum_le : ∀ (l : List (Fin x)),
      (l.map fun y => if bef' y = true then litCount (u y) else 0).sum ≤
        (l.map fun y => (u y).length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have := litCount_le_length (u hd)
      split_ifs <;> omega
  have hsumBef_le : sumBefLits u bef' ≤
      (List.finRange x).foldl (fun acc y => acc + (u y).length) 0 := by
    rw [sumBefLits_eq_sum, foldl_add_eq_sum, Nat.zero_add, Finset.sum_filter, Fin.sum_univ_def]
    exact hsum_le (List.finRange x)
  cases tgt' with
  | none =>
    simp only [FateInv] at hinv'
    let bef : Fin x → Bool := fun v =>
      (List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)
    let P := ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length
    let Δ := sumBefLits u bef'
    have hsum := copyless_eval_sum u hcopy α bef' [] (Or.inl rfl)
    simp only [Valuation.evalWord_nil, List.length_nil, Nat.zero_add, litCount, List.countP_nil,
      List.any_nil, Bool.false_or] at hsum
    have hfilt : Finset.univ.filter (fun v =>
        ((List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)) = true) =
        Finset.univ.filter (fun v => bef v = true) := rfl
    rw [hfilt] at hsum
    refine ⟨(bef, none), P, Δ, ?_, rfl, by omega, hsumBef_le⟩
    simp [fateStepBool, bef, Δ]
  | some yStar =>
    simp only [FateInv] at hinv'
    rcases hinv' with ⟨hby, L', R', hyStar, hP'⟩
    obtain ⟨k, hk⟩ := evalWord_split_at_pos α (u yStar) L' R' b_tgt hyStar
    let left := (u yStar).take k.val
    let bef : Fin x → Bool := fun v =>
      left.any (· == Sum.inl v) ||
        (List.finRange x).any fun y => bef' y && (u y).any (· == Sum.inl v)
    let Δ := litCount left + sumBefLits u bef'
    have hΔ_le : Δ ≤ (List.finRange x).foldl (fun acc y => acc + (u y).length) 0 := by
      rw [foldl_add_eq_sum, Nat.zero_add]
      have hlit_left : litCount left ≤ (u yStar).length :=
        (litCount_le_length left).trans (by simp [left])
      have hsum_split : ((List.finRange x).map (fun y => (u y).length)).sum =
          ∑ y : Fin x, (u y).length := (Fin.sum_univ_def _).symm
      rw [hsum_split]
      have hsub : sumBefLits u bef' ≤
          ∑ y ∈ Finset.univ.erase yStar, (u y).length := by
        rw [sumBefLits_eq_sum]
        calc ∑ y ∈ Finset.univ.filter (fun y => bef' y = true), litCount (u y)
            ≤ ∑ y ∈ Finset.univ.filter (fun y => bef' y = true), (u y).length :=
              Finset.sum_le_sum fun y _ => litCount_le_length (u y)
          _ ≤ ∑ y ∈ Finset.univ.erase yStar, (u y).length := by
              refine Finset.sum_le_sum_of_subset fun y hy => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              rintro rfl; rw [hby] at hy; cases hy
      have htotal :=
        Finset.add_sum_erase Finset.univ (fun y => (u y).length) (Finset.mem_univ yStar)
      omega
    have hsum := copyless_eval_sum u hcopy α bef' left (Or.inr ⟨yStar, k, hby, rfl⟩)
    dsimp only at hsum
    have hsum' : (α.evalWord ((u yStar).take k.val)).length +
        ∑ y ∈ Finset.univ.filter (fun y => bef' y = true), (α.apply u y).length =
        litCount left + sumBefLits u bef' +
        ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length := hsum
    rcases hk with ⟨hmid, hleft⟩ | ⟨xStar, L₀, R₀, hmid, hxStar, hleft⟩
    · let P := ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length
      refine ⟨(bef, none), P, Δ, ?_, rfl, by rw [← hleft] at hP'; omega, hΔ_le⟩
      simp only [fateStepBool, hby, Bool.not_false, Bool.true_and, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_false, decide_eq_true_eq,
        List.all_eq_true, true_implies, beq_iff_eq]
      exact ⟨k, ⟨⟨hmid, fun _ => rfl⟩, rfl⟩⟩
    · have hbx : bef xStar = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        simp only [bef, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, beq_iff_eq] at htrue
        rcases htrue with ⟨s, hs, rfl⟩ | ⟨y, hyb, s, hs, rfl⟩
        · rw [List.mem_iff_getElem] at hs
          obtain ⟨j, hj, hget⟩ := hs
          have hjk : j < k.val := by simp only [left, List.length_take] at hj; omega
          have hget' : (u yStar)[j]'(by omega) = Sum.inl xStar := by
            simpa [left] using hget
          have ⟨_, heq⟩ := hcopy yStar yStar ⟨j, by omega⟩ k xStar hget' hmid
          simp only at heq
          omega
        · rw [List.mem_iff_getElem] at hs
          obtain ⟨j, hj, hget⟩ := hs
          have ⟨hy_eq, _⟩ := hcopy y yStar ⟨j, hj⟩ k xStar hget hmid
          subst hy_eq; rw [hby] at hyb; cases hyb
      let P := L₀.length + ∑ v ∈ Finset.univ.filter (fun v => bef v = true), (α v).length
      refine ⟨(bef, some xStar), P, Δ, ?_, ⟨hbx, L₀, R₀, hxStar, rfl⟩, ?_, hΔ_le⟩
      · simp only [fateStepBool, hby, Bool.not_false, Bool.true_and, List.any_eq_true,
          List.mem_finRange, true_and, Bool.and_eq_true, reduceCtorEq, decide_false,
          Bool.false_and, Bool.false_or, decide_eq_true_eq, List.all_eq_true, true_implies,
          beq_iff_eq]
        exact ⟨k, ⟨⟨hmid, fun _ => rfl⟩, rfl⟩⟩
      · rw [hleft, List.length_append] at hP'
        omega

/-! ### Phase 2: Initial-Valuation Invariance of Infinite Output -/

/-- For any copyless sequence of updates `us`, unboundedness of the output variable's length
starting from an arbitrary valuation `α₀` is equivalent to unboundedness from `Valuation.empty`. -/
theorem runVal_from_unbounded_iff {a b : ℕ} (T : FinNBT a b)
    (α₀ : Valuation (Fin T.numVars) (Fin b)) (us : ωSequence (VarUpdate (Fin T.numVars) (Fin b)))
    (hcopy : ∀ n, (us n).IsCopyless) :
    let valFrom : ℕ → Valuation (Fin T.numVars) (Fin b) :=
      fun n => Nat.rec α₀ (fun k α => α.apply (us k)) n
    (∀ k, ∃ n, k ≤ (valFrom n T.outVar).length) ↔
      (∀ k, ∃ n, k ≤ (runVal us n T.outVar).length) := by
  intro valFrom
  have hval_zero : valFrom 0 = α₀ := rfl
  have hval_succ : ∀ n, valFrom (n + 1) = (valFrom n).apply (us n) := fun _ => rfl
  let diff : ℕ → Fin T.numVars → ℕ :=
    fun n => Nat.rec (fun v => (α₀ v).length)
      (fun k d y => ((us k y).filterMap (Sum.elim (fun v => some (d v)) fun _ => none)).sum) n
  have hdiff_zero : ∀ v, diff 0 v = (α₀ v).length := fun _ => rfl
  have hdiff_succ : ∀ n y, diff (n + 1) y =
      ((us n y).filterMap (Sum.elim (fun v => some (diff n v)) fun _ => none)).sum :=
    fun _ _ => rfl
  have hword_len : ∀ (α β : Valuation (Fin T.numVars) (Fin b)) (d : Fin T.numVars → ℕ),
      (∀ v, (α v).length = (β v).length + d v) →
      ∀ w : List (Fin T.numVars ⊕ Fin b),
        (α.evalWord w).length = (β.evalWord w).length +
          (w.filterMap (Sum.elim (fun v => some (d v)) fun _ => none)).sum := by
    intro α β d hd w
    induction w with
    | nil => simp
    | cons s rest ih =>
      cases s with
      | inl v => simp only [Valuation.evalWord_cons_inl, List.length_append, List.filterMap_cons,
          Sum.elim_inl, List.sum_cons, hd v, ih]; omega
      | inr c => simp only [Valuation.evalWord_cons_inr, List.length_cons, List.filterMap_cons,
          Sum.elim_inr, ih]; omega
  have hlen_eq : ∀ n v, (valFrom n v).length = (runVal us n v).length + diff n v := by
    intro n
    induction n with
    | zero => intro v; simp [hval_zero, hdiff_zero, Valuation.empty_var]
    | succ n ih =>
      intro v
      rw [hval_succ, runVal_succ, hdiff_succ]
      exact hword_len _ _ _ ih (us n v)
  have hsum_mono : ∀ n, ∑ v : Fin T.numVars, diff (n + 1) v ≤ ∑ v : Fin T.numVars, diff n v := by
    intro n
    have hstep : ∀ (w : List (Fin T.numVars ⊕ Fin b)),
        (∀ (i j : Fin w.length) (v : Fin T.numVars), w[i] = Sum.inl v → w[j] = Sum.inl v → i = j) →
        (w.filterMap (Sum.elim (fun v => some (diff n v)) fun _ => none)).sum =
          ∑ v ∈ Finset.univ.filter (fun v => w.any (· == Sum.inl v) = true), diff n v := by
      intro w hnd
      induction w with
      | nil => simp
      | cons s rest ih =>
        have hnd' : ∀ (i j : Fin rest.length) (v : Fin T.numVars),
            rest[i] = Sum.inl v → rest[j] = Sum.inl v → i = j := by
          intro i j v hi hj; exact Fin.succ_inj.mp (hnd i.succ j.succ v hi hj)
        cases s with
        | inr c =>
          have hfilt :
              Finset.univ.filter (fun v => (Sum.inr c :: rest).any (· == Sum.inl v) = true) =
              Finset.univ.filter (fun v => rest.any (· == Sum.inl v) = true) := by
            ext v; simp
          rw [hfilt]
          simp only [List.filterMap_cons, Sum.elim_inr, ih hnd']
        | inl v₀ =>
          have hnotmem : rest.any (· == Sum.inl v₀) = false := by
            rw [Bool.eq_false_iff]
            intro ht; rw [List.any_eq_true] at ht
            obtain ⟨_, hm, hb⟩ := ht; rw [beq_iff_eq] at hb; subst hb
            rw [List.mem_iff_getElem] at hm; obtain ⟨j, hj, hg⟩ := hm
            have := congrArg Fin.val (hnd ⟨0, by simp⟩ ⟨j + 1, by simp [hj]⟩ v₀ rfl hg)
            simp at this
          have hfilt :
              Finset.univ.filter (fun v => (Sum.inl v₀ :: rest).any (· == Sum.inl v) = true) =
              insert v₀ (Finset.univ.filter (fun v => rest.any (· == Sum.inl v) = true)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              List.any_cons, Bool.or_eq_true, beq_iff_eq, Sum.inl.injEq]; tauto
          have hv0_not : v₀ ∉ Finset.univ.filter (fun v => rest.any (· == Sum.inl v) = true) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hnotmem]
            exact Bool.false_ne_true
          rw [hfilt, Finset.sum_insert hv0_not]
          simp only [List.filterMap_cons, Sum.elim_inl, List.sum_cons, ih hnd']
    let W := (List.finRange T.numVars).flatMap (us n)
    have hndW : ∀ (i j : Fin W.length) (v : Fin T.numVars),
        W[i] = Sum.inl v → W[j] = Sum.inl v → i = j := by
      intro i j v hi hj
      obtain ⟨y₁, k₁, hg₁, hp₁⟩ := getElem_flatMap_finRange (us n) (List.finRange T.numVars) i.isLt
      obtain ⟨y₂, k₂, hg₂, hp₂⟩ := getElem_flatMap_finRange (us n) (List.finRange T.numVars) j.isLt
      have ⟨hy, hk⟩ := hcopy n _ _ k₁ k₂ v (hg₁.symm.trans hi) (hg₂.symm.trans hj)
      have hy12 : y₁ = y₂ := Fin.ext (by
        have := (List.Nodup.getElem_inj_iff (List.nodup_finRange T.numVars)).mp hy
        exact this)
      subst hy12
      exact Fin.ext (by omega)
    have hW_sum : (W.filterMap (Sum.elim (fun v => some (diff n v)) fun _ => none)).sum =
        ∑ y : Fin T.numVars, diff (n + 1) y := by
      have hfm : ∀ l : List (Fin T.numVars),
          ((l.flatMap (us n)).filterMap (Sum.elim (fun v => some (diff n v)) fun _ => none)).sum =
            (l.map fun y => diff (n + 1) y).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.flatMap_cons, List.filterMap_append, List.sum_append, List.map_cons,
            List.sum_cons, ih, hdiff_succ]
      rw [hfm, ← Fin.sum_univ_def]
    rw [← hW_sum, hstep W hndW]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hdiff_le : ∀ n, diff n T.outVar ≤ ∑ v : Fin T.numVars, (α₀ v).length := by
    intro n
    have hsum_le : ∑ v : Fin T.numVars, diff n v ≤ ∑ v : Fin T.numVars, diff 0 v := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (hsum_mono n).trans ih
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ T.outVar)).trans hsum_le
  constructor
  · intro hunb k
    obtain ⟨n, hn⟩ := hunb (k + ∑ v : Fin T.numVars, (α₀ v).length)
    have heq := hlen_eq n T.outVar
    have hle := hdiff_le n
    exact ⟨n, by omega⟩
  · intro hunb k
    obtain ⟨n, hn⟩ := hunb k
    have heq := hlen_eq n T.outVar
    exact ⟨n, by omega⟩

end

end Papers.arxiv_1910_09072
