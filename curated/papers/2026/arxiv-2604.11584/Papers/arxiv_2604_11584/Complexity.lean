module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11584.Hyperplane
public import Papers.arxiv_2604_11584.RootLoss

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Branch-and-Bound Worst-Case Complexity

This module formalizes the variable-dichotomy branch-and-bound tree model, continuous-to-integer
node feasibility equivalence, and worst-case node complexity bounds (`prop:complexity`) under
affine general position of the threshold hyperplane arrangement, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.NodeBox`, `Papers.arxiv_2604_11584.rootBox`,
  `Papers.arxiv_2604_11584.IsNodeRelaxFeasible`,
  `Papers.arxiv_2604_11584.isNodeRelaxFeasible_iff_exists_fR_lt_top`,
  `Papers.arxiv_2604_11584.isNodeRelaxFeasible_iff_exists_thresholdPattern`: binary variable-
  dichotomy branch-and-bound boxes and equivalence between finite-objective continuous node
  relaxation feasibility and integer threshold-pattern feasibility inside the box.
* `Papers.arxiv_2604_11584.BnBTree`, `Papers.arxiv_2604_11584.IsValidBnBTree`,
  `Papers.arxiv_2604_11584.IsOptimalBnBTree`,
  `Papers.arxiv_2604_11584.prop_complexity`: binary variable-dichotomy branch-and-bound trees,
  unconditional $2 \cdot 4^n$ node bound, and polynomial $2(2n+1)^{p+1}$ bound under
  `IsThresholdGeneralPosition`.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
228–260):
* `Mathemetical_Formulation.tex`, `prop:complexity` (Proposition 5, lines 232–259):
  `NodeBox`, `IsNodeRelaxFeasible`, `BnBTree`, `IsValidBnBTree`, `IsOptimalBnBTree`,
  `prop_complexity`.

## Formalization Notes

* In `Sections/Mathemetical_Formulation.tex` lines 232–245 (`prop:complexity`, Proposition 5), the
  polynomial bound $\mathcal{O}(n^{p+1})$ requires affine general position of the threshold
  hyperplane arrangement (`IsThresholdGeneralPosition X y μ`); the coincident-threshold
  counterexample without general position is formalized in `ComplexityCounterexample.lean`
  (`README.md#formalization-notes` §4).
-/

public section
noncomputable section

open HyperplaneArrangement
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_11584

/-! ### Variable-dichotomy branch-and-bound boxes and node feasibility -/

/-- Node box bounds `(lM, lP, uM, uP)` for binary branching variables `(zM, zP)`. -/
structure NodeBox (n : ℕ) where
  /-- Coordinatewise lower bounds `ℓ⁻` on negative-outlier indicators `z⁻`. -/
  lM : Fin n → ℝ
  /-- Coordinatewise lower bounds `ℓ⁺` on positive-outlier indicators `z⁺`. -/
  lP : Fin n → ℝ
  /-- Coordinatewise upper bounds `u⁻` on negative-outlier indicators `z⁻`. -/
  uM : Fin n → ℝ
  /-- Coordinatewise upper bounds `u⁺` on positive-outlier indicators `z⁺`. -/
  uP : Fin n → ℝ

@[ext]
theorem NodeBox.ext {n : ℕ} {a b : NodeBox n}
    (hlM : a.lM = b.lM) (hlP : a.lP = b.lP) (huM : a.uM = b.uM) (huP : a.uP = b.uP) :
    a = b := by
  cases a; cases b; simp only [NodeBox.mk.injEq]; exact ⟨hlM, hlP, huM, huP⟩

/-- Root node box `[0, 1]^n × [0, 1]^n`. -/
def rootBox (n : ℕ) : NodeBox n where
  lM := fun _ ↦ 0
  lP := fun _ ↦ 0
  uM := fun _ ↦ 1
  uP := fun _ ↦ 1

theorem rootBox_def (n : ℕ) :
    rootBox n = { lM := fun _ ↦ 0, lP := fun _ ↦ 0, uM := fun _ ↦ 1, uP := fun _ ↦ 1 } := by rfl

/-- Membership of `(zM, zP)` in the node box `b`. -/
@[expose]
def InBox {n : ℕ} (b : NodeBox n) (zM zP : Fin n → ℝ) : Prop :=
  ∀ i, b.lM i ≤ zM i ∧ zM i ≤ b.uM i ∧ b.lP i ≤ zP i ∧ zP i ≤ b.uP i

theorem inBox_iff {n : ℕ} {b : NodeBox n} {zM zP : Fin n → ℝ} :
    InBox b zM zP ↔ ∀ i, b.lM i ≤ zM i ∧ zM i ≤ b.uM i ∧ b.lP i ≤ zP i ∧ zP i ≤ b.uP i :=
  Iff.rfl

/-- Left child box obtained by branching `z_v ≤ 0` (`u_v := 0`). -/
def fixZero {n : ℕ} (b : NodeBox n) (v : Fin n × Bool) : NodeBox n :=
  if v.2 then { b with uP := Function.update b.uP v.1 0 }
  else { b with uM := Function.update b.uM v.1 0 }

/-- Right child box obtained by branching `z_v ≥ 1` (`l_v := 1`). -/
def fixOne {n : ℕ} (b : NodeBox n) (v : Fin n × Bool) : NodeBox n :=
  if v.2 then { b with lP := Function.update b.lP v.1 1 }
  else { b with lM := Function.update b.lM v.1 1 }

theorem fixZero_false {n : ℕ} (b : NodeBox n) (i : Fin n) :
    fixZero b (i, false) = { b with uM := Function.update b.uM i 0 } := by rfl

theorem fixZero_true {n : ℕ} (b : NodeBox n) (i : Fin n) :
    fixZero b (i, true) = { b with uP := Function.update b.uP i 0 } := by rfl

theorem fixOne_false {n : ℕ} (b : NodeBox n) (i : Fin n) :
    fixOne b (i, false) = { b with lM := Function.update b.lM i 1 } := by rfl

theorem fixOne_true {n : ℕ} (b : NodeBox n) (i : Fin n) :
    fixOne b (i, true) = { b with lP := Function.update b.lP i 1 } := by rfl

/-- A variable `(i, isPlus)` is unfixed in `b` when its lower bound is `0` and upper bound is `1`.
-/
@[expose]
def isUnfixed {n : ℕ} (b : NodeBox n) (v : Fin n × Bool) : Prop :=
  if v.2 then b.lP v.1 = 0 ∧ b.uP v.1 = 1 else b.lM v.1 = 0 ∧ b.uM v.1 = 1

theorem isUnfixed_iff {n : ℕ} (b : NodeBox n) (v : Fin n × Bool) :
    isUnfixed b v ↔
      (if v.2 then b.lP v.1 = 0 ∧ b.uP v.1 = 1 else b.lM v.1 = 0 ∧ b.uM v.1 = 1) := by rfl

/-- Well-formed binary branching box: every bound coordinate is `0` or `1` with `l ≤ u`. -/
@[expose]
def IsBinaryBox {n : ℕ} (b : NodeBox n) : Prop :=
  ∀ i, (b.lM i = 0 ∨ b.lM i = 1) ∧ (b.uM i = 0 ∨ b.uM i = 1) ∧ b.lM i ≤ b.uM i ∧
    (b.lP i = 0 ∨ b.lP i = 1) ∧ (b.uP i = 0 ∨ b.uP i = 1) ∧ b.lP i ≤ b.uP i

theorem isBinaryBox_rootBox (n : ℕ) : IsBinaryBox (rootBox n) :=
  fun _ ↦ ⟨.inl rfl, .inr rfl, zero_le_one, .inl rfl, .inr rfl, zero_le_one⟩

theorem IsBinaryBox.fixZero {n : ℕ} {b : NodeBox n} (hb : IsBinaryBox b) {v : Fin n × Bool}
    (hv : isUnfixed b v) : IsBinaryBox (fixZero b v) := by
  intro i
  rcases v with ⟨i₀, isPlus⟩
  cases isPlus
  · rw [fixZero_false]
    simp only [isUnfixed, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hi : i = i₀
    · subst hi; simp [hv.1, (hb i).2.2.2]
    · simp [Function.update_of_ne hi, hb i]
  · rw [fixZero_true]
    simp only [isUnfixed, ↓reduceIte] at hv
    by_cases hi : i = i₀
    · subst hi; simp [hv.1, (hb i).1, (hb i).2.1, (hb i).2.2.1]
    · simp [Function.update_of_ne hi, hb i]

theorem IsBinaryBox.fixOne {n : ℕ} {b : NodeBox n} (hb : IsBinaryBox b) {v : Fin n × Bool}
    (hv : isUnfixed b v) : IsBinaryBox (fixOne b v) := by
  intro i
  rcases v with ⟨i₀, isPlus⟩
  cases isPlus
  · rw [fixOne_false]
    simp only [isUnfixed, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hi : i = i₀
    · subst hi; simp [hv.2, (hb i).2.2.2]
    · simp [Function.update_of_ne hi, hb i]
  · rw [fixOne_true]
    simp only [isUnfixed, ↓reduceIte] at hv
    by_cases hi : i = i₀
    · subst hi; simp [hv.2, (hb i).1, (hb i).2.1, (hb i).2.2.1]
    · simp [Function.update_of_ne hi, hb i]

theorem inBox_fixZero_or_fixOne {n : ℕ} {b : NodeBox n} {zM zP : Fin n → ℝ}
    (hzM : IsBinaryVec zM) (hzP : IsBinaryVec zP) (hin : InBox b zM zP) (v : Fin n × Bool) :
    InBox (fixZero b v) zM zP ∨ InBox (fixOne b v) zM zP := by
  rcases v with ⟨i₀, isPlus⟩
  cases isPlus
  · rcases hzM i₀ with h0 | h1
    · left; intro i; rw [fixZero_false]
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]
        exact ⟨(hin i).1, by linarith [h0], (hin i).2.2⟩
      · simp only [Function.update_of_ne hi]; exact hin i
    · right; intro i; rw [fixOne_false]
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]
        exact ⟨by linarith [h1], (hin i).2.1, (hin i).2.2⟩
      · simp only [Function.update_of_ne hi]; exact hin i
  · rcases hzP i₀ with h0 | h1
    · left; intro i; rw [fixZero_true]
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]
        exact ⟨(hin i).1, (hin i).2.1, (hin i).2.2.1, by linarith [h0]⟩
      · simp only [Function.update_of_ne hi]; exact hin i
    · right; intro i; rw [fixOne_true]
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]
        exact ⟨(hin i).1, (hin i).2.1, by linarith [h1], (hin i).2.2.2⟩
      · simp only [Function.update_of_ne hi]; exact hin i

theorem not_inBox_both_fixZero_fixOne {n : ℕ} {b₁ b₂ : NodeBox n} {v : Fin n × Bool}
    {zM zP : Fin n → ℝ} (h₁ : InBox (fixZero b₁ v) zM zP) (h₂ : InBox (fixOne b₂ v) zM zP) :
    False := by
  rcases v with ⟨i₀, isPlus⟩
  cases isPlus
  · have ha := (h₁ i₀).2.1; have hb := (h₂ i₀).1
    simp [fixZero] at ha; simp [fixOne] at hb; linarith
  · have ha := (h₁ i₀).2.2.2; have hb := (h₂ i₀).2.2.1
    simp [fixZero] at ha; simp [fixOne] at hb; linarith

/-- Number of unfixed branching variables in `b`. -/
def unfixedCount {n : ℕ} (b : NodeBox n) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Fin n × Bool ↦ isUnfixed b v).card

theorem unfixedCount_le (n : ℕ) (b : NodeBox n) : unfixedCount b ≤ 2 * n := by
  classical
  have hle : (Finset.univ.filter fun v : Fin n × Bool ↦ isUnfixed b v).card ≤
      (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_filter_le _ _
  have hc : (Finset.univ : Finset (Fin n × Bool)).card = 2 * n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  exact hle.trans_eq hc

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem unfixedCount_fixZero {n : ℕ} {b : NodeBox n} {v : Fin n × Bool} (hv : isUnfixed b v) :
    unfixedCount (fixZero b v) + 1 = unfixedCount b := by
  classical
  have heq : (Finset.univ.filter fun w : Fin n × Bool ↦ isUnfixed (fixZero b v) w) =
      (Finset.univ.filter fun w : Fin n × Bool ↦ isUnfixed b w).erase v := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hw : w = v
    · rw [hw]
      rcases v with ⟨i₀, isPlus₀⟩
      cases isPlus₀ <;> simp [fixZero, isUnfixed]
    · rcases v with ⟨i₀, isPlus₀⟩; rcases w with ⟨i, isPlus⟩
      have hne : isPlus = isPlus₀ → i ≠ i₀ := fun hp hi ↦ hw (Prod.ext hi hp)
      constructor
      · intro h; refine ⟨hw, ?_⟩
        cases isPlus₀ <;> cases isPlus
        · simpa only [fixZero_false, isUnfixed, Bool.false_eq_true, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
        · simpa only [fixZero_false, isUnfixed, ↓reduceIte] using h
        · simpa only [fixZero_true, isUnfixed, Bool.false_eq_true, ↓reduceIte] using h
        · simpa only [fixZero_true, isUnfixed, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
      · rintro ⟨_, h⟩
        cases isPlus₀ <;> cases isPlus
        · simpa only [fixZero_false, isUnfixed, Bool.false_eq_true, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
        · simpa only [fixZero_false, isUnfixed, ↓reduceIte] using h
        · simpa only [fixZero_true, isUnfixed, Bool.false_eq_true, ↓reduceIte] using h
        · simpa only [fixZero_true, isUnfixed, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
  dsimp only [unfixedCount]; rw [heq]
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)

theorem unfixedCount_fixOne {n : ℕ} {b : NodeBox n} {v : Fin n × Bool} (hv : isUnfixed b v) :
    unfixedCount (fixOne b v) + 1 = unfixedCount b := by
  classical
  have heq : (Finset.univ.filter fun w : Fin n × Bool ↦ isUnfixed (fixOne b v) w) =
      (Finset.univ.filter fun w : Fin n × Bool ↦ isUnfixed b w).erase v := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hw : w = v
    · rw [hw]
      rcases v with ⟨i₀, isPlus₀⟩
      cases isPlus₀ <;> simp [fixOne, isUnfixed]
    · rcases v with ⟨i₀, isPlus₀⟩; rcases w with ⟨i, isPlus⟩
      have hne : isPlus = isPlus₀ → i ≠ i₀ := fun hp hi ↦ hw (Prod.ext hi hp)
      constructor
      · intro h; refine ⟨hw, ?_⟩
        cases isPlus₀ <;> cases isPlus
        · simpa only [fixOne_false, isUnfixed, Bool.false_eq_true, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
        · simpa only [fixOne_false, isUnfixed, ↓reduceIte] using h
        · simpa only [fixOne_true, isUnfixed, Bool.false_eq_true, ↓reduceIte] using h
        · simpa only [fixOne_true, isUnfixed, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
      · rintro ⟨_, h⟩
        cases isPlus₀ <;> cases isPlus
        · simpa only [fixOne_false, isUnfixed, Bool.false_eq_true, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
        · simpa only [fixOne_false, isUnfixed, ↓reduceIte] using h
        · simpa only [fixOne_true, isUnfixed, Bool.false_eq_true, ↓reduceIte] using h
        · simpa only [fixOne_true, isUnfixed, ↓reduceIte,
            Function.update_of_ne (hne rfl)] using h
  dsimp only [unfixedCount]; rw [heq]
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)

/-- Finite-objective continuous relaxation feasibility at node box `b`. -/
@[expose]
def IsNodeRelaxFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (b : NodeBox n) : Prop :=
  ∃ (β : EuclideanSpace ℝ (Fin p)) (w z wM wP zM zP : Fin n → ℝ),
    IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧ InBox b zM zP ∧
      (∀ i, zM i = 0 → wM i = 0) ∧ (∀ i, zP i = 0 → wP i = 0)

theorem isNodeRelaxFeasible_iff_exists_fR_lt_top {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (b : NodeBox n) :
    IsNodeRelaxFeasible X y μ b ↔ ∃ β : EuclideanSpace ℝ (Fin p),
      fR X y lam μ b.lM b.lP b.uM b.uP d β < ⊤ := by
  constructor
  · rintro ⟨β, w, z, wM, wP, zM, zP, hfeas, hbox, hM0, hP0⟩
    refine ⟨β, ?_⟩
    rw [prop_fR_separable X y lam μ hμ b.lM b.lP b.uM b.uP d (fun i ↦ (hd i).le)]
    have hfin : perspHAObj X y lam μ d β w z wM wP zM zP =
        (perspHAObjReal X y lam μ d β w z wM wP zM zP : EReal) :=
      perspHAObj_eq_coe_real X y lam μ d β w z wM wP zM zP
        (fun i ↦ (hfeas.1 i).2.2.1) (fun i ↦ (hfeas.1 i).2.1.1) hP0 hM0
    have hle : sInf {v : EReal | ∃ w z wM wP zM zP : Fin n → ℝ,
        IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
          (∀ i, b.lM i ≤ zM i ∧ zM i ≤ b.uM i ∧ b.lP i ≤ zP i ∧ zP i ≤ b.uP i) ∧
          v = perspHAObj X y lam μ d β w z wM wP zM zP} ≤
        (perspHAObjReal X y lam μ d β w z wM wP zM zP : EReal) :=
      hfin ▸ sInf_le ⟨w, z, wM, wP, zM, zP, hfeas, hbox, rfl⟩
    exact hle.trans_lt (EReal.coe_lt_top _)
  · rintro ⟨β, hlt⟩
    rw [prop_fR_separable X y lam μ hμ b.lM b.lP b.uM b.uP d (fun i ↦ (hd i).le)] at hlt
    rw [sInf_lt_iff] at hlt
    obtain ⟨v, ⟨w, z, wM, wP, zM, zP, hfeas, hbox, rfl⟩, hv⟩ := hlt
    have hne_top : perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤ :=
      (hv.trans_le le_top).ne
    have hM0 : ∀ i, zM i = 0 → wM i = 0 := fun i hzi ↦ by
      by_contra hne
      have hnb : ((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) ≠ ⊥ := by
        have h0 : ((μ * z i : ℝ) : EReal) ≤
            ((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) :=
          le_add_of_nonneg_right
            (mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg _ _))
        intro hb; rw [hb] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
      have hterm : (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
          (d i : EReal) * perspSq (wM i) (zM i)) = ⊤ := by
        rw [hzi, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos (hd i),
          EReal.add_top_of_ne_bot hnb]
      have hsum : (∑ j, (((μ * z j : ℝ) : EReal) + (d j : EReal) * perspSq (wP j) (zP j) +
          (d j : EReal) * perspSq (wM j) (zM j))) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm]
        refine EReal.top_add_of_ne_bot fun hb ↦ ?_
        have hlb : ∑ j ∈ Finset.univ.erase i, ((μ * z j : ℝ) : EReal) ≤
            ∑ j ∈ Finset.univ.erase i, (((μ * z j : ℝ) : EReal) +
              (d j : EReal) * perspSq (wP j) (zP j) +
              (d j : EReal) * perspSq (wM j) (zM j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hp := mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wP j) (zP j))
            have hm := mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wM j) (zM j))
            simpa [add_assoc] using le_add_of_nonneg_right (add_nonneg hp hm)
        rw [← ereal_coe_sum, hb] at hlb; exact EReal.coe_ne_bot _ (le_bot_iff.mp hlb)
      rw [perspHAObj_def, hsum, EReal.coe_add_top] at hne_top
      exact hne_top rfl
    have hP0 : ∀ i, zP i = 0 → wP i = 0 := fun i hzi ↦ by
      by_contra hne
      have hnb : (d i : EReal) * perspSq (wM i) (zM i) ≠ ⊥ := by
        have h0 : (0 : EReal) ≤ (d i : EReal) * perspSq (wM i) (zM i) :=
          mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg _ _)
        intro hb; rw [hb] at h0; exact absurd h0 (by decide)
      have hterm : (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
          (d i : EReal) * perspSq (wM i) (zM i)) = ⊤ := by
        rw [hzi, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos (hd i), EReal.coe_add_top,
          EReal.top_add_of_ne_bot hnb]
      have hsum : (∑ j, (((μ * z j : ℝ) : EReal) + (d j : EReal) * perspSq (wP j) (zP j) +
          (d j : EReal) * perspSq (wM j) (zM j))) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm]
        refine EReal.top_add_of_ne_bot fun hb ↦ ?_
        have hlb : ∑ j ∈ Finset.univ.erase i, ((μ * z j : ℝ) : EReal) ≤
            ∑ j ∈ Finset.univ.erase i, (((μ * z j : ℝ) : EReal) +
              (d j : EReal) * perspSq (wP j) (zP j) +
              (d j : EReal) * perspSq (wM j) (zM j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hp := mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wP j) (zP j))
            have hm := mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wM j) (zM j))
            simpa [add_assoc] using le_add_of_nonneg_right (add_nonneg hp hm)
        rw [← ereal_coe_sum, hb] at hlb; exact EReal.coe_ne_bot _ (le_bot_iff.mp hlb)
      rw [perspHAObj_def, hsum, EReal.coe_add_top] at hne_top
      exact hne_top rfl
    exact ⟨β, w, z, wM, wP, zM, zP, hfeas, hbox, hM0, hP0⟩

/-- Equivalence between finite-objective continuous node feasibility on a binary box and
existence of a feasible integer threshold pattern `(zM, zP)` inside that box. -/
theorem isNodeRelaxFeasible_iff_exists_thresholdPattern {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {b : NodeBox n} (hb : IsBinaryBox b) :
    IsNodeRelaxFeasible X y μ b ↔
      ∃ (β : EuclideanSpace ℝ (Fin p)) (zM zP : Fin n → ℝ),
        IsThresholdPatternFeasible X y μ β zM zP ∧ InBox b zM zP := by
  have hsqrt : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rintro ⟨β, w, z, wM, wP, zM, zP, hfeas, hbox, hM0, hP0⟩
    have hlM_bd : ∀ i, b.lM i = 1 → residual X y β i ≤ -Real.sqrt (2 * μ) := fun i hl ↦ by
      have hzM1 : zM i = 1 := le_antisymm (hfeas.1 i).2.1.2 (by linarith [(hbox i).1])
      have hzP0 : zP i = 0 := by linarith [(hfeas.1 i).1.2, (hfeas.1 i).2.2.1, (hfeas.2.2.2.2 i).1]
      have hwP0 : wP i = 0 := hP0 i hzP0
      have hw_eq : w i = -wM i := by linarith [(hfeas.2.2.2.2 i).2]
      have habs := hfeas.2.2.2.1 i
      rw [show 1 - zM i - zP i = 0 by linarith, mul_zero, abs_nonpos_iff, sub_eq_zero] at habs
      have hlin := (hfeas.2.2.1 i).1
      rw [hzM1, mul_one] at hlin
      linarith
    have hlP_bd : ∀ i, b.lP i = 1 → Real.sqrt (2 * μ) ≤ residual X y β i := fun i hl ↦ by
      have hzP1 : zP i = 1 := le_antisymm (hfeas.1 i).2.2.2 (by linarith [(hbox i).2.2.1])
      have hzM0 : zM i = 0 := by linarith [(hfeas.1 i).1.2, (hfeas.1 i).2.1.1, (hfeas.2.2.2.2 i).1]
      have hwM0 : wM i = 0 := hM0 i hzM0
      have hw_eq : w i = wP i := by linarith [(hfeas.2.2.2.2 i).2]
      have habs := hfeas.2.2.2.1 i
      rw [show 1 - zM i - zP i = 0 by linarith, mul_zero, abs_nonpos_iff, sub_eq_zero] at habs
      have hlin := (hfeas.2.2.1 i).2
      rw [hzP1, mul_one] at hlin
      linarith
    have huM_bd : ∀ i, b.uM i = 0 → -Real.sqrt (2 * μ) ≤ residual X y β i := fun i hu ↦ by
      have hzM0 : zM i = 0 := le_antisymm (by linarith [(hbox i).2.1]) (hfeas.1 i).2.1.1
      have hwM0 : wM i = 0 := hM0 i hzM0
      have hw_eq : w i = wP i := by linarith [(hfeas.2.2.2.2 i).2]
      have hwP_nn : 0 ≤ wP i := (hfeas.2.1 i).2
      have habs := (abs_le.mp (hfeas.2.2.2.1 i)).1
      have hzP_nn : 0 ≤ zP i := (hfeas.1 i).2.2.1
      nlinarith
    have huP_bd : ∀ i, b.uP i = 0 → residual X y β i ≤ Real.sqrt (2 * μ) := fun i hu ↦ by
      have hzP0 : zP i = 0 := le_antisymm (by linarith [(hbox i).2.2.2]) (hfeas.1 i).2.2.1
      have hwP0 : wP i = 0 := hP0 i hzP0
      have hw_eq : w i = -wM i := by linarith [(hfeas.2.2.2.2 i).2]
      have hwM_nn : 0 ≤ wM i := (hfeas.2.1 i).1
      have habs := (abs_le.mp (hfeas.2.2.2.1 i)).2
      have hzM_nn : 0 ≤ zM i := (hfeas.1 i).2.1.1
      nlinarith
    let zM' : Fin n → ℝ := fun i ↦
      if b.lM i = 1 then 1
      else if b.lP i = 1 then 0
      else if residual X y β i < -Real.sqrt (2 * μ) then 1
      else 0
    let zP' : Fin n → ℝ := fun i ↦
      if b.lM i = 1 then 0
      else if b.lP i = 1 then 1
      else if Real.sqrt (2 * μ) < residual X y β i then 1
      else 0
    refine ⟨β, zM', zP', ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      fun i hm hp ↦ ?_⟩, fun i ↦ ?_⟩
    · dsimp only [zM']; split_ifs <;> simp
    · dsimp only [zP']; split_ifs <;> simp
    · dsimp only [zM', zP']; split_ifs with h1 h2 h3 h4
      all_goals first | (norm_num; done) | linarith [hsqrt]
    · intro hm; dsimp only [zM'] at hm; split_ifs at hm with h1 h2 h3
      · exact hlM_bd i h1
      · norm_num at hm
      · exact h3.le
      · norm_num at hm
    · intro hp; dsimp only [zP'] at hp; split_ifs at hp with h1 h2 h3
      · norm_num at hp
      · exact hlP_bd i h2
      · exact h3.le
      · norm_num at hp
    · dsimp only [zM'] at hm; dsimp only [zP'] at hp
      by_cases h1 : b.lM i = 1
      · rw [ite_eq_left h1] at hm; norm_num at hm
      · by_cases h2 : b.lP i = 1
        · rw [ite_eq_right h1, ite_eq_left h2] at hp; norm_num at hp
        · by_cases h3 : residual X y β i < -Real.sqrt (2 * μ)
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hm; norm_num at hm
          · by_cases h4 : Real.sqrt (2 * μ) < residual X y β i
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h4] at hp; norm_num at hp
            · exact abs_le.mpr ⟨not_lt.mp h3, not_lt.mp h4⟩
    · have hlM_le : b.lM i ≤ zM' i := by
        rcases (hb i).1 with hl0 | hl1
        · rw [hl0]; dsimp only [zM']; split_ifs <;> norm_num
        · rw [hl1]; dsimp only [zM']; rw [ite_eq_left hl1]
      have huM_le : zM' i ≤ b.uM i := by
        rcases (hb i).2.1 with hu0 | hu1
        · rw [hu0]
          have hl0 : b.lM i ≠ 1 := by linarith [(hb i).2.2.1]
          have hnot : ¬ residual X y β i < -Real.sqrt (2 * μ) := by linarith [huM_bd i hu0]
          dsimp only [zM']
          rw [ite_eq_right hl0]
          by_cases h2 : b.lP i = 1
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2, ite_eq_right hnot]
        · rw [hu1]; dsimp only [zM']; split_ifs <;> norm_num
      have hlP_le : b.lP i ≤ zP' i := by
        rcases (hb i).2.2.2.1 with hl0 | hl1
        · rw [hl0]; dsimp only [zP']; split_ifs <;> norm_num
        · rw [hl1]
          have hlM_ne : b.lM i ≠ 1 := fun h1 ↦ by linarith [hlM_bd i h1, hlP_bd i hl1]
          dsimp only [zP']
          rw [ite_eq_right hlM_ne, ite_eq_left hl1]
      have huP_le : zP' i ≤ b.uP i := by
        rcases (hb i).2.2.2.2.1 with hu0 | hu1
        · rw [hu0]
          have hl0 : b.lP i ≠ 1 := by linarith [(hb i).2.2.2.2.2]
          have hnot : ¬ Real.sqrt (2 * μ) < residual X y β i := by linarith [huP_bd i hu0]
          dsimp only [zP']
          by_cases h1 : b.lM i = 1
          · rw [ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right hl0, ite_eq_right hnot]
        · rw [hu1]; dsimp only [zP']; split_ifs <;> norm_num
      exact ⟨hlM_le, huM_le, hlP_le, huP_le⟩
  · rintro ⟨β, zM, zP, ⟨hzM, hzP, hzsum, hrm, hrp, hr0⟩, hbox⟩
    let wM : Fin n → ℝ := fun i ↦ if zM i = 1 then -residual X y β i else 0
    let wP : Fin n → ℝ := fun i ↦ if zP i = 1 then residual X y β i else 0
    let w : Fin n → ℝ := fun i ↦ wP i - wM i
    let z : Fin n → ℝ := fun i ↦ zP i + zM i
    refine ⟨β, w, z, wM, wP, zM, zP, ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      fun i ↦ ⟨rfl, rfl⟩⟩, hbox, fun i hi ↦ by simp [wM, hi], fun i hi ↦ by simp [wP, hi]⟩
    · refine ⟨⟨by linarith [hzM.nonneg i, hzP.nonneg i], by linarith [hzsum i]⟩,
        hzM.mem_Icc i, hzP.mem_Icc i⟩
    · constructor <;> dsimp only [wM, wP] <;> split_ifs with h
      · linarith [hrm i h]
      · exact le_rfl
      · linarith [hrp i h]
      · exact le_rfl
    · constructor <;> dsimp only [wM, wP] <;> split_ifs with h
      · rw [h, mul_one]; linarith [hrm i h]
      · rcases hzM i with h0 | h1
        · simp [h0]
        · exact absurd h1 h
      · rw [h, mul_one]; exact hrp i h
      · rcases hzP i with h0 | h1
        · simp [h0]
        · exact absurd h1 h
    · rcases hzM i with hm | hm <;> rcases hzP i with hp | hp
      · simpa [w, wM, wP, hm, hp] using hr0 i hm hp
      · simp [w, wM, wP, hm, hp]
      · simp [w, wM, wP, hm, hp]
      · exfalso; linarith [hzsum i]

theorem isNodeRelaxFeasible_rootBox {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsNodeRelaxFeasible X y μ (rootBox n) := by
  rw [isNodeRelaxFeasible_iff_exists_thresholdPattern hμ (isBinaryBox_rootBox n)]
  let β : EuclideanSpace ℝ (Fin p) := 0
  let zM : Fin n → ℝ := fun i ↦ if residual X y β i < -Real.sqrt (2 * μ) then 1 else 0
  let zP : Fin n → ℝ := fun i ↦ if Real.sqrt (2 * μ) < residual X y β i then 1 else 0
  have hsqrt : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨β, zM, zP, ⟨fun i ↦ by dsimp [zM]; split_ifs <;> simp,
    fun i ↦ by dsimp [zP]; split_ifs <;> simp, fun i ↦ by dsimp [zM, zP]; split_ifs <;> linarith,
    fun i hm ↦ by dsimp [zM] at hm; split_ifs at hm with h <;> [exact h.le; norm_num at hm],
    fun i hp ↦ by dsimp [zP] at hp; split_ifs at hp with h <;> [exact h.le; norm_num at hp],
    fun i hm hp ↦ ?_⟩, fun i ↦ by
    dsimp [rootBox, zM, zP]; constructor <;> split_ifs <;> norm_num⟩
  dsimp [zM, zP] at hm hp
  by_cases h1 : residual X y β i < -Real.sqrt (2 * μ)
  · rw [ite_eq_left h1] at hm; norm_num at hm
  · by_cases h2 : Real.sqrt (2 * μ) < residual X y β i
    · rw [ite_eq_left h2] at hp; norm_num at hp
    · exact abs_le.mpr ⟨not_lt.mp h1, not_lt.mp h2⟩

/-! ### Branch-and-bound tree model and complexity bound (`prop:complexity`) -/

/-- Binary variable-dichotomy branch-and-bound tree indexed by node box bounds. -/
inductive BnBTree (n : ℕ) where
  | leaf (b : NodeBox n) (feasible : Bool) : BnBTree n
  | branch (b : NodeBox n) (v : Fin n × Bool) (left right : BnBTree n) : BnBTree n

/-- Total number of nodes (internal + leaves) in a branch-and-bound tree. -/
def BnBTree.numNodes {n : ℕ} : BnBTree n → ℕ
  | .leaf _ _ => 1
  | .branch _ _ l r => 1 + l.numNodes + r.numNodes

/-- Total number of leaves in a branch-and-bound tree. -/
def BnBTree.numLeaves {n : ℕ} : BnBTree n → ℕ
  | .leaf _ _ => 1
  | .branch _ _ l r => l.numLeaves + r.numLeaves

@[simp]
theorem BnBTree.numLeaves_leaf {n : ℕ} (b : NodeBox n) (f : Bool) :
    (BnBTree.leaf b f).numLeaves = 1 := by rfl

@[simp]
theorem BnBTree.numLeaves_branch {n : ℕ} (b : NodeBox n) (v : Fin n × Bool)
    (l r : BnBTree n) :
    (BnBTree.branch b v l r).numLeaves = l.numLeaves + r.numLeaves := by rfl

/-- Number of feasible (`true`) leaves in a branch-and-bound tree. -/
def BnBTree.numTrueLeaves {n : ℕ} : BnBTree n → ℕ
  | .leaf _ true => 1
  | .leaf _ false => 0
  | .branch _ _ l r => l.numTrueLeaves + r.numTrueLeaves

/-- Number of infeasible (`false`) leaves in a branch-and-bound tree. -/
def BnBTree.numFalseLeaves {n : ℕ} : BnBTree n → ℕ
  | .leaf _ true => 0
  | .leaf _ false => 1
  | .branch _ _ l r => l.numFalseLeaves + r.numFalseLeaves

/-- List of node boxes of feasible (`true`) leaves in a branch-and-bound tree. -/
def BnBTree.trueLeafBoxes {n : ℕ} : BnBTree n → List (NodeBox n)
  | .leaf b true => [b]
  | .leaf _ false => []
  | .branch _ _ l r => l.trueLeafBoxes ++ r.trueLeafBoxes

theorem BnBTree.numNodes_add_one_eq_two_mul_numLeaves {n : ℕ} (T : BnBTree n) :
    T.numNodes + 1 = 2 * T.numLeaves := by
  induction T with
  | leaf _ _ => simp [numNodes, numLeaves]
  | branch _ _ l r ihl ihr =>
    simp only [numNodes, numLeaves]; omega

theorem BnBTree.numLeaves_eq_true_add_false {n : ℕ} (T : BnBTree n) :
    T.numLeaves = T.numTrueLeaves + T.numFalseLeaves := by
  induction T with
  | leaf _ f => cases f <;> simp [numLeaves, numTrueLeaves, numFalseLeaves]
  | branch _ _ l r ihl ihr =>
    simp only [numLeaves, numTrueLeaves, numFalseLeaves]; omega

theorem BnBTree.length_trueLeafBoxes {n : ℕ} (T : BnBTree n) :
    T.trueLeafBoxes.length = T.numTrueLeaves := by
  induction T with
  | leaf _ f => cases f <;> simp [trueLeafBoxes, numTrueLeaves]
  | branch _ _ l r ihl ihr =>
    simp only [trueLeafBoxes, numTrueLeaves, List.length_append, ihl, ihr]

/-- Structural validity of a variable-dichotomy branch-and-bound tree for the hyperplane-arrangement
perspective formulation: infeasible nodes are immediately fathomed as `leaf b false`, feasible
`leaf b true` nodes admit a feasible threshold pattern in `b`, and internal nodes branch on an
unfixed variable `v` via `fixZero b v` and `fixOne b v`. -/
inductive IsValidBnBTree {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) :
    BnBTree n → NodeBox n → Prop where
  | leaf_true {b : NodeBox n}
      (hfeas : ∃ (β : EuclideanSpace ℝ (Fin p)) (zM zP : Fin n → ℝ),
        IsThresholdPatternFeasible X y μ β zM zP ∧ InBox b zM zP) :
      IsValidBnBTree X y μ (.leaf b true) b
  | leaf_false {b : NodeBox n}
      (hinfeas : ¬ IsNodeRelaxFeasible X y μ b) :
      IsValidBnBTree X y μ (.leaf b false) b
  | branch {b : NodeBox n} {v : Fin n × Bool} {l r : BnBTree n}
      (hfeas : IsNodeRelaxFeasible X y μ b) (hunf : isUnfixed b v)
      (hl : IsValidBnBTree X y μ l (fixZero b v))
      (hr : IsValidBnBTree X y μ r (fixOne b v)) :
      IsValidBnBTree X y μ (.branch b v l r) b

/-- Optimal-relaxation branch-and-bound tree: leaves are fathomed by integer optimality
(`leaf_true`), node-relaxation infeasibility (`leaf_false`), or primal-incumbent bounding
(`leaf_bound`), and every internal `branch b v l r` selects an unfixed variable `v` that is
strictly fractional at an optimal solution of the node relaxation. -/
inductive IsOptimalBnBTree {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) : BnBTree n → NodeBox n → Prop where
  | leaf_true {b : NodeBox n}
      {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ}
      (hfeas : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP)
      (hbox : InBox b zM zP) (hzM : IsBinaryVec zM) (hzP : IsBinaryVec zP)
      (hM0 : ∀ i, zM i = 0 → wM i = 0) (hP0 : ∀ i, zP i = 0 → wP i = 0)
      (hopt : ∀ β' w' z' wM' wP' zM' zP',
        IsPerspHARelaxFeasible X y μ β' w' z' wM' wP' zM' zP' → InBox b zM' zP' →
          perspHAObj X y lam μ d β w z wM wP zM zP ≤
            perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP') :
      IsOptimalBnBTree X y lam μ d (.leaf b true) b
  | leaf_false {b : NodeBox n}
      (hinfeas : ¬ IsNodeRelaxFeasible X y μ b) :
      IsOptimalBnBTree X y lam μ d (.leaf b false) b
  | leaf_bound {b : NodeBox n} {f : Bool}
      {β_inc : EuclideanSpace ℝ (Fin p)} {w_inc z_inc wM_inc wP_inc zM_inc zP_inc : Fin n → ℝ}
      (hflag : f = true ↔ IsNodeRelaxFeasible X y μ b)
      (hinc : IsPerspHAIntFeasible X y μ β_inc w_inc z_inc wM_inc wP_inc zM_inc zP_inc)
      (hbound : ∀ β' w' z' wM' wP' zM' zP',
        IsPerspHARelaxFeasible X y μ β' w' z' wM' wP' zM' zP' → InBox b zM' zP' →
          perspHAObj X y lam μ d β_inc w_inc z_inc wM_inc wP_inc zM_inc zP_inc ≤
            perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP') :
      IsOptimalBnBTree X y lam μ d (.leaf b f) b
  | branch {b : NodeBox n} {v : Fin n × Bool} {l r : BnBTree n}
      {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ}
      (hfeas : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP)
      (hbox : InBox b zM zP)
      (hM0 : ∀ i, zM i = 0 → wM i = 0) (hP0 : ∀ i, zP i = 0 → wP i = 0)
      (hopt : ∀ β' w' z' wM' wP' zM' zP',
        IsPerspHARelaxFeasible X y μ β' w' z' wM' wP' zM' zP' → InBox b zM' zP' →
          perspHAObj X y lam μ d β w z wM wP zM zP ≤
            perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP')
      (hfrac : if v.2 then 0 < zP v.1 ∧ zP v.1 < 1 else 0 < zM v.1 ∧ zM v.1 < 1)
      (hunf : isUnfixed b v)
      (hl : IsOptimalBnBTree X y lam μ d l (fixZero b v))
      (hr : IsOptimalBnBTree X y lam μ d r (fixOne b v)) :
      IsOptimalBnBTree X y lam μ d (.branch b v l r) b

theorem IsOptimalBnBTree.isValidBnBTree {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {lam μ : ℝ} (hμ : 0 < μ) {d : Fin n → ℝ}
    {T : BnBTree n} {b₀ : NodeBox n} (hb : IsBinaryBox b₀)
    (hopt : IsOptimalBnBTree X y lam μ d T b₀) :
    IsValidBnBTree X y μ T b₀ := by
  induction hopt with
  | leaf_true hfeas hbox hzM hzP hM0 hP0 _ =>
    refine .leaf_true ?_
    exact (isNodeRelaxFeasible_iff_exists_thresholdPattern hμ hb).mp
      ⟨_, _, _, _, _, _, _, hfeas, hbox, hM0, hP0⟩
  | leaf_false hinfeas => exact .leaf_false hinfeas
  | @leaf_bound b f _ _ _ _ _ _ _ hflag _ _ =>
    cases f with
    | true =>
      exact .leaf_true ((isNodeRelaxFeasible_iff_exists_thresholdPattern hμ hb).mp
        (hflag.mp rfl))
    | false =>
      exact .leaf_false fun hf ↦ Bool.noConfusion (hflag.mpr hf).symm
  | branch hfeas hbox hM0 hP0 _ _ hunf _ _ ihl ihr =>
    exact .branch ⟨_, _, _, _, _, _, _, hfeas, hbox, hM0, hP0⟩ hunf
      (ihl (hb.fixZero hunf)) (ihr (hb.fixOne hunf))

theorem IsValidBnBTree.numLeaves_le_pow {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {T : BnBTree n} {b₀ : NodeBox n}
    (hval : IsValidBnBTree X y μ T b₀) :
    T.numLeaves ≤ 2 ^ (unfixedCount b₀) := by
  induction hval with
  | leaf_true _ => simp only [BnBTree.numLeaves]; exact Nat.one_le_two_pow
  | leaf_false _ => simp only [BnBTree.numLeaves]; exact Nat.one_le_two_pow
  | @branch b v l r _ hunf _ _ ihl ihr =>
    have hc1 := unfixedCount_fixZero hunf
    have hc2 := unfixedCount_fixOne hunf
    have hpow : 2 ^ unfixedCount b =
        2 ^ unfixedCount (fixZero b v) + 2 ^ unfixedCount (fixOne b v) := by
      rw [← hc1, pow_succ, mul_two]
      congr 1
      exact congrArg (2 ^ ·)
        (by omega : unfixedCount (fixZero b v) = unfixedCount (fixOne b v))
    rw [hpow, BnBTree.numLeaves]
    exact Nat.add_le_add ihl ihr

theorem IsValidBnBTree.numNodes_le_four_pow {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {T : BnBTree n} (hval : IsValidBnBTree X y μ T (rootBox n)) :
    T.numNodes + 1 ≤ 2 * 4 ^ n := by
  have h1 := hval.numLeaves_le_pow
  have h2 := unfixedCount_le n (rootBox n)
  have hpow : 2 ^ unfixedCount (rootBox n) ≤ 4 ^ n := by
    calc 2 ^ unfixedCount (rootBox n) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) h2
      _ = (2 ^ 2) ^ n := by rw [pow_mul]
      _ = 4 ^ n := by norm_num
  have h3 := T.numNodes_add_one_eq_two_mul_numLeaves
  omega

theorem IsValidBnBTree.numFalseLeaves_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ) {T : BnBTree n} {b₀ : NodeBox n}
    (hb : IsBinaryBox b₀) (hval : IsValidBnBTree X y μ T b₀)
    (hfeas : IsNodeRelaxFeasible X y μ b₀) :
    T.numFalseLeaves ≤ unfixedCount b₀ * T.numTrueLeaves ∧ 1 ≤ T.numTrueLeaves := by
  induction hval with
  | leaf_true _ => simp [BnBTree.numFalseLeaves, BnBTree.numTrueLeaves]
  | leaf_false hinfeas => exact absurd hfeas hinfeas
  | @branch b v l r _ hunf hl hr ihl ihr =>
    obtain ⟨β, zM, zP, hpat, hin⟩ :=
      (isNodeRelaxFeasible_iff_exists_thresholdPattern hμ hb).mp hfeas
    have hsplit : IsNodeRelaxFeasible X y μ (fixZero b v) ∨
        IsNodeRelaxFeasible X y μ (fixOne b v) := by
      rcases inBox_fixZero_or_fixOne hpat.1 hpat.2.1 hin v with hL | hR
      · left; exact (isNodeRelaxFeasible_iff_exists_thresholdPattern hμ (hb.fixZero hunf)).mpr
          ⟨β, zM, zP, hpat, hL⟩
      · right; exact (isNodeRelaxFeasible_iff_exists_thresholdPattern hμ (hb.fixOne hunf)).mpr
          ⟨β, zM, zP, hpat, hR⟩
    have hc0 : unfixedCount (fixZero b v) + 1 = unfixedCount b := unfixedCount_fixZero hunf
    have hc1 : unfixedCount (fixOne b v) + 1 = unfixedCount b := unfixedCount_fixOne hunf
    by_cases hL : IsNodeRelaxFeasible X y μ (fixZero b v) <;>
      by_cases hR : IsNodeRelaxFeasible X y μ (fixOne b v)
    · obtain ⟨hFL, hTL⟩ := ihl (hb.fixZero hunf) hL
      obtain ⟨hFR, hTR⟩ := ihr (hb.fixOne hunf) hR
      have h1 : unfixedCount (fixZero b v) ≤ unfixedCount b := by omega
      have h2 : unfixedCount (fixOne b v) ≤ unfixedCount b := by omega
      have hFL' := hFL.trans (Nat.mul_le_mul_right _ h1)
      have hFR' := hFR.trans (Nat.mul_le_mul_right _ h2)
      simp only [BnBTree.numFalseLeaves, BnBTree.numTrueLeaves]
      refine ⟨?_, by omega⟩
      calc l.numFalseLeaves + r.numFalseLeaves
          ≤ unfixedCount b * l.numTrueLeaves + unfixedCount b * r.numTrueLeaves :=
            Nat.add_le_add hFL' hFR'
        _ = unfixedCount b * (l.numTrueLeaves + r.numTrueLeaves) := by ring
    · obtain ⟨hFL, hTL⟩ := ihl (hb.fixZero hunf) hL
      have hr_leaf : r = .leaf (fixOne b v) false := by
        cases hr with
        | leaf_true hf =>
          exfalso
          exact hR ((isNodeRelaxFeasible_iff_exists_thresholdPattern hμ (hb.fixOne hunf)).mpr hf)
        | leaf_false _ => rfl
        | branch hf _ _ _ => exact absurd hf hR
      rw [hr_leaf]
      simp only [BnBTree.numFalseLeaves, BnBTree.numTrueLeaves, add_zero]
      refine ⟨?_, hTL⟩
      calc l.numFalseLeaves + 1 ≤ unfixedCount (fixZero b v) * l.numTrueLeaves + l.numTrueLeaves :=
            Nat.add_le_add hFL hTL
        _ = (unfixedCount (fixZero b v) + 1) * l.numTrueLeaves := by ring
        _ = unfixedCount b * l.numTrueLeaves := by rw [hc0]
    · obtain ⟨hFR, hTR⟩ := ihr (hb.fixOne hunf) hR
      have hl_leaf : l = .leaf (fixZero b v) false := by
        cases hl with
        | leaf_true hf =>
          exfalso
          exact hL ((isNodeRelaxFeasible_iff_exists_thresholdPattern hμ (hb.fixZero hunf)).mpr hf)
        | leaf_false _ => rfl
        | branch hf _ _ _ => exact absurd hf hL
      rw [hl_leaf]
      simp only [BnBTree.numFalseLeaves, BnBTree.numTrueLeaves, zero_add]
      refine ⟨?_, hTR⟩
      calc 1 + r.numFalseLeaves ≤ r.numTrueLeaves + unfixedCount (fixOne b v) * r.numTrueLeaves :=
            Nat.add_le_add hTR hFR
        _ = (unfixedCount (fixOne b v) + 1) * r.numTrueLeaves := by ring
        _ = unfixedCount b * r.numTrueLeaves := by rw [hc1]
    · exfalso; exact hsplit.elim hL hR

private lemma trueLeafBoxes_sub_box {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ : ℝ} {T : BnBTree n} {b₀ : NodeBox n} (hval : IsValidBnBTree X y μ T b₀)
    {b : NodeBox n} (hb : b ∈ T.trueLeafBoxes) {zM zP : Fin n → ℝ} (hin : InBox b zM zP) :
    InBox b₀ zM zP := by
  induction hval generalizing b with
  | leaf_true _ =>
    simp only [BnBTree.trueLeafBoxes, List.mem_singleton] at hb
    rwa [← hb]
  | leaf_false _ => simp [BnBTree.trueLeafBoxes] at hb
  | @branch b' v l r _ hunf _ _ ihl ihr =>
    simp only [BnBTree.trueLeafBoxes, List.mem_append] at hb
    rcases hb with hbL | hbR
    · have h0 := ihl hbL hin
      intro i; have h0i := h0 i; rcases v with ⟨i₀, isPlus⟩
      cases isPlus
      · rw [fixZero_false] at h0i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self] at h0i
          simp only [isUnfixed] at hunf
          exact ⟨h0i.1, h0i.2.1.trans (by linarith [hunf.2]), h0i.2.2⟩
        · simp only [Function.update_of_ne hi] at h0i; exact h0i
      · rw [fixZero_true] at h0i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self] at h0i
          simp only [isUnfixed] at hunf
          exact ⟨h0i.1, h0i.2.1, h0i.2.2.1, h0i.2.2.2.trans (by linarith [hunf.2])⟩
        · simp only [Function.update_of_ne hi] at h0i; exact h0i
    · have h1 := ihr hbR hin
      intro i; have h1i := h1 i; rcases v with ⟨i₀, isPlus⟩
      cases isPlus
      · rw [fixOne_false] at h1i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self] at h1i
          simp only [isUnfixed] at hunf
          exact ⟨(by linarith [hunf.1] : b'.lM i ≤ 1).trans h1i.1, h1i.2⟩
        · simp only [Function.update_of_ne hi] at h1i; exact h1i
      · rw [fixOne_true] at h1i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self] at h1i
          simp only [isUnfixed] at hunf
          exact ⟨h1i.1, h1i.2.1, (by linarith [hunf.1] : b'.lP i ≤ 1).trans h1i.2.2.1, h1i.2.2.2⟩
        · simp only [Function.update_of_ne hi] at h1i; exact h1i

private lemma trueLeafBoxes_pairwise_disjoint {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {T : BnBTree n} {b₀ : NodeBox n}
    (hval : IsValidBnBTree X y μ T b₀) :
    T.trueLeafBoxes.Pairwise fun b₁ b₂ ↦ ∀ zM zP, ¬ (InBox b₁ zM zP ∧ InBox b₂ zM zP) := by
  induction hval with
  | leaf_true _ => simp [BnBTree.trueLeafBoxes]
  | leaf_false _ => simp [BnBTree.trueLeafBoxes]
  | @branch b v l r _ _ hl hr ihl ihr =>
    rw [BnBTree.trueLeafBoxes, List.pairwise_append]
    refine ⟨ihl, ihr, fun b₁ hb₁ b₂ hb₂ zM zP ⟨hin₁, hin₂⟩ ↦ ?_⟩
    exact not_inBox_both_fixZero_fixOne
      (trueLeafBoxes_sub_box hl hb₁ hin₁) (trueLeafBoxes_sub_box hr hb₂ hin₂)

private lemma trueLeafBoxes_mem_witness {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ : ℝ} {T : BnBTree n} {b₀ : NodeBox n} (hval : IsValidBnBTree X y μ T b₀)
    {b : NodeBox n} (hb : b ∈ T.trueLeafBoxes) :
    ∃ (β : EuclideanSpace ℝ (Fin p)) (zM zP : Fin n → ℝ),
      IsThresholdPatternFeasible X y μ β zM zP ∧ InBox b zM zP := by
  induction hval with
  | leaf_true hfeas =>
    simp only [BnBTree.trueLeafBoxes, List.mem_singleton] at hb
    rwa [hb]
  | leaf_false _ => simp [BnBTree.trueLeafBoxes] at hb
  | branch _ _ _ _ ihl ihr =>
    simp only [BnBTree.trueLeafBoxes, List.mem_append] at hb
    exact hb.elim ihl ihr

theorem IsValidBnBTree.numTrueLeaves_le_patterns {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ) (hgp : IsThresholdGeneralPosition X y μ)
    {T : BnBTree n} {b₀ : NodeBox n} (hval : IsValidBnBTree X y μ T b₀) :
    T.numTrueLeaves ≤ ∑ k ∈ Finset.range (p + 1), (2 * n).choose k ∧
      T.numTrueLeaves ≤ (2 * n + 1) ^ p := by
  classical
  let P := {zp : (Fin n → ℝ) × (Fin n → ℝ) //
    ∃ β : EuclideanSpace ℝ (Fin p), IsThresholdPatternFeasible X y μ β zp.1 zp.2}
  let _ : Finite P :=
    Finite.of_injective (f := fun q : P ↦
      (fun i ↦ decide (q.1.1 i = 1), fun i ↦ decide (q.1.2 i = 1))) fun q₁ q₂ h ↦ by
      apply Subtype.ext; obtain ⟨_, h1⟩ := q₁.2; obtain ⟨_, h2⟩ := q₂.2
      ext i <;> [have h' := congrFun (congrArg Prod.fst h) i;
        have h' := congrFun (congrArg Prod.snd h) i]
      · rcases h1.1 i with hm1 | hm1 <;> rcases h2.1 i with hm2 | hm2 <;> simp_all
      · rcases h1.2.1 i with hp1 | hp1 <;> rcases h2.2.1 i with hp2 | hp2 <;> simp_all
  let _ : Fintype P := Fintype.ofFinite P
  have hgp_card := card_generalPosition_thresholdPatterns_le hμ hgp
  have hin : ∀ b ∈ T.trueLeafBoxes, ∃ q : P, InBox b q.1.1 q.1.2 := fun b hb ↦ by
    obtain ⟨β, zM, zP, hpat, hin⟩ := trueLeafBoxes_mem_witness hval hb
    exact ⟨⟨(zM, zP), ⟨β, hpat⟩⟩, hin⟩
  have hroot := isNodeRelaxFeasible_rootBox X y hμ
  obtain ⟨β₀, zM₀, zP₀, hpat₀, _⟩ :=
    (isNodeRelaxFeasible_iff_exists_thresholdPattern hμ (isBinaryBox_rootBox n)).mp hroot
  let q₀ : P := ⟨(zM₀, zP₀), ⟨β₀, hpat₀⟩⟩
  let pick : NodeBox n → P := fun b ↦
    if h : b ∈ T.trueLeafBoxes then (hin b h).choose else q₀
  have hpick_mem : ∀ b ∈ T.trueLeafBoxes, InBox b (pick b).1.1 (pick b).1.2 := fun b hb ↦ by
    dsimp only [pick]; split_ifs; exact (hin b hb).choose_spec
  have hnodup_aux : ∀ L₀ : List (NodeBox n),
      L₀.Pairwise (fun b₁ b₂ ↦ ∀ zM zP, ¬ (InBox b₁ zM zP ∧ InBox b₂ zM zP)) →
      (∀ b ∈ L₀, InBox b (pick b).1.1 (pick b).1.2) →
      (L₀.map pick).Nodup := by
    intro L₀ hpw hmem
    induction L₀ with
    | nil => simp
    | cons a as ih =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.map_cons,
        List.nodup_cons, List.mem_map] at hpw hmem ⊢
      refine ⟨?_, ih hpw.2 hmem.2⟩
      rintro ⟨b, hb_mem, hbeq⟩
      have h1 := hmem.1
      have h2 := hmem.2 b hb_mem
      rw [hbeq] at h2
      exact hpw.1 b hb_mem _ _ ⟨h1, h2⟩
  have hnodup : (T.trueLeafBoxes.map pick).Nodup :=
    hnodup_aux T.trueLeafBoxes (trueLeafBoxes_pairwise_disjoint hval) hpick_mem
  have hlen : T.numTrueLeaves ≤ Fintype.card P := by
    rw [← T.length_trueLeafBoxes, ← List.length_map pick]
    exact hnodup.length_le_card
  exact ⟨hlen.trans hgp_card.2.1, hlen.trans hgp_card.2.2⟩

/-- Branch-and-bound worst-case node complexity bound: for any valid variable-dichotomy
branch-and-bound tree `T` starting from `rootBox n`, `T.numNodes + 1 ≤ 2 * 4 ^ n` holds
unconditionally; and whenever `0 < μ` and the threshold hyperplane arrangement is in general
position (`IsThresholdGeneralPosition X y μ`), `T.numNodes + 1 ≤ 2 * (2 * n + 1) ^ (p + 1)`
and `T.numNodes + 1 ≤ 2 * (2 * n + 1) * ∑ k ∈ Finset.range (p + 1), (2 * n).choose k`. -/
theorem prop_complexity {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hgp : IsThresholdGeneralPosition X y μ) {T : BnBTree n}
    (hval : IsValidBnBTree X y μ T (rootBox n)) :
    T.numNodes + 1 ≤ 2 * 4 ^ n ∧
      T.numNodes + 1 ≤ 2 * (2 * n + 1) * ∑ k ∈ Finset.range (p + 1), (2 * n).choose k ∧
      T.numNodes + 1 ≤ 2 * (2 * n + 1) ^ (p + 1) := by
  have h4 := hval.numNodes_le_four_pow
  have hF := (hval.numFalseLeaves_le hμ (isBinaryBox_rootBox n)
    (isNodeRelaxFeasible_rootBox X y hμ)).1
  have hu := unfixedCount_le n (rootBox n)
  have hT := hval.numTrueLeaves_le_patterns hμ hgp
  have hL : T.numLeaves ≤ (2 * n + 1) * T.numTrueLeaves := by
    rw [T.numLeaves_eq_true_add_false]
    have hF' := hF.trans (Nat.mul_le_mul_right _ hu)
    linarith
  have hN := T.numNodes_add_one_eq_two_mul_numLeaves
  refine ⟨h4, ?_, ?_⟩
  · calc T.numNodes + 1 = 2 * T.numLeaves := hN
      _ ≤ 2 * ((2 * n + 1) * T.numTrueLeaves) := Nat.mul_le_mul_left 2 hL
      _ = 2 * (2 * n + 1) * T.numTrueLeaves := by ring
      _ ≤ 2 * (2 * n + 1) * ∑ k ∈ Finset.range (p + 1), (2 * n).choose k :=
          Nat.mul_le_mul_left _ hT.1
  · calc T.numNodes + 1 = 2 * T.numLeaves := hN
      _ ≤ 2 * ((2 * n + 1) * T.numTrueLeaves) := Nat.mul_le_mul_left 2 hL
      _ ≤ 2 * ((2 * n + 1) * (2 * n + 1) ^ p) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hT.2)
      _ = 2 * (2 * n + 1) ^ (p + 1) := by rw [pow_succ']

attribute [nolint defsWithUnderscore] BnBTree.numFalseLeaves BnBTree.numLeaves BnBTree.numNodes
  BnBTree.numTrueLeaves BnBTree.trueLeafBoxes InBox IsBinaryBox IsNodeRelaxFeasible NodeBox.lM
  NodeBox.lP NodeBox.uM NodeBox.uP fixOne fixZero isUnfixed rootBox unfixedCount

end Papers.arxiv_2604_11584
