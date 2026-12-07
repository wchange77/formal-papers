module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Jaillet, Jiashuo Jiang, Konstantina
   Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou, "Online Scheduling for LLM Inference with
   KV Cache Constraints", arXiv:2502.07115 (v1), https://arxiv.org/abs/2502.07115v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2502_07115.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finish-Time Linear Programming Relaxation and Latency Lower Bounds

Formalizes the finish-time linear programming relaxation (`eq:LPmem`, `eq:LPmem2`), the
inversion-free LP optimality and prefix volume bound (`claim:tStar`), and the hindsight optimal
end-to-end latency lower bounds with exact and imperfect output-length predictions (`lemma:LBOPT`
and `lemma:LBOPT2`) for `arXiv:2502.07115v1`.
-/

public section

namespace Papers.arxiv_2502_07115

open LinearProgramming
open scoped Papers.arxiv_2502_07115.KVSchedule

/-! ### Memory-Volume Scaling Inequalities -/

/-- Under multiplicative prediction error `o_pred ≤ α * o_true` (`α ≥ 1`, `o_true ≥ 1`), the
predicted KV-cache memory volume satisfies `memVolume s o_pred ≤ α ^ 2 * memVolume s o_true`. -/
theorem memVolume_le_sq_mul_memVolume {s o_true o_pred : ℕ} {α : ℝ}
    (ho : 1 ≤ o_true) (hpred : (o_pred : ℝ) ≤ α * (o_true : ℝ)) (hα : 1 ≤ α) :
    (memVolume s o_pred : ℝ) ≤ α ^ 2 * (memVolume s o_true : ℝ) := by
  rw [memVolume_cast, memVolume_cast]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hot : (1 : ℝ) ≤ o_true := Nat.one_le_cast.mpr ho
  have h1 : (s : ℝ) * o_pred ≤ α ^ 2 * ((s : ℝ) * o_true) := by
    have hα2 : α ≤ α ^ 2 := by nlinarith
    calc (s : ℝ) * o_pred ≤ (s : ℝ) * (α * o_true) := mul_le_mul_of_nonneg_left hpred hs
      _ = α * ((s : ℝ) * o_true) := by ring
      _ ≤ α ^ 2 * ((s : ℝ) * o_true) := mul_le_mul_of_nonneg_right hα2 (by positivity)
  have h2 : (o_pred : ℝ) * (o_pred + 1) ≤ α ^ 2 * ((o_true : ℝ) * (o_true + 1)) := by
    have hmul := mul_le_mul hpred (by linarith : (o_pred : ℝ) + 1 ≤ α * ((o_true : ℝ) + 1))
      (by positivity) (by positivity)
    linarith
  linarith

/-- If `o_hi ≤ 2 * o_lo`, then `memVolume s o_hi ≤ 4 * memVolume s o_lo` in `ℕ`. -/
theorem memVolume_le_four_mul_of_le_two_mul {s o_lo o_hi : ℕ} (h : o_hi ≤ 2 * o_lo) :
    memVolume s o_hi ≤ 4 * memVolume s o_lo := by
  have h1 := two_mul_memVolume s o_hi
  have h2 := two_mul_memVolume s o_lo
  have h3 : 2 * memVolume s o_hi ≤ 2 * (4 * memVolume s o_lo) := by nlinarith
  omega

/-- If `o_hi ≤ 2 * o_lo`, then `(memVolume s o_hi : ℝ) ≤ 4 * (memVolume s o_lo : ℝ)`. -/
theorem quarter_memVolume_le_of_le_two_mul {s o_lo o_hi : ℕ} (h : o_hi ≤ 2 * o_lo) :
    (memVolume s o_hi : ℝ) ≤ 4 * (memVolume s o_lo : ℝ) := by
  exact_mod_cast memVolume_le_four_mul_of_le_two_mul h

/-! ### Finish-Time LP Relaxation and Inequality-Form LP Bridge -/

section FinishLP

/-- Number of requests with predicted output length equal to `o` (`\tilde{n}_o`). -/
@[expose] def predCount {ι : Type*} [Fintype ι] (predOut : ι → ℕ) (o : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ predOut i = o)).card

lemma predCount_def {ι : Type*} [Fintype ι] (predOut : ι → ℕ) (o : ℕ) :
    predCount predOut o = (Finset.univ.filter (fun i ↦ predOut i = o)).card := rfl

@[simp, grind =]
lemma predCount_apply {ι : Type*} [Fintype ι] (predOut : ι → ℕ) (o : ℕ) :
    predCount predOut o = (Finset.univ.filter (fun i ↦ predOut i = o)).card := rfl

/-- Feasibility predicate for the finish-time LP relaxation (`eq:LPmem`, `eq:LPmem2`). -/
@[expose] def IsFinishLPFeasible (s : ℕ) (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ)
    (a : ℕ → ℕ → ℝ) : Prop :=
  (∀ t ∈ Finset.Icc 1 Tbar,
    ∑ t' ∈ Finset.Icc 1 t, ∑ o ∈ Finset.Icc 1 O, a o t' * (memVolume s o : ℝ) ≤ (t : ℝ) * cap) ∧
    (∀ o ∈ Finset.Icc 1 O, ∑ t ∈ Finset.Icc 1 Tbar, a o t = (n_tilde o : ℝ)) ∧
    (∀ o ∈ Finset.Icc 1 O, ∀ t ∈ Finset.Icc 1 Tbar, 0 ≤ a o t)

lemma isFinishLPFeasible_def (s : ℕ) (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :
    IsFinishLPFeasible s cap O Tbar n_tilde a =
      ((∀ t ∈ Finset.Icc 1 Tbar, ∑ t' ∈ Finset.Icc 1 t,
        ∑ o ∈ Finset.Icc 1 O, a o t' * (memVolume s o : ℝ) ≤ (t : ℝ) * cap) ∧
        (∀ o ∈ Finset.Icc 1 O, ∑ t ∈ Finset.Icc 1 Tbar, a o t = (n_tilde o : ℝ)) ∧
        (∀ o ∈ Finset.Icc 1 O, ∀ t ∈ Finset.Icc 1 Tbar, 0 ≤ a o t)) := rfl

@[simp, grind =]
lemma isFinishLPFeasible_iff (s : ℕ) (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :
    IsFinishLPFeasible s cap O Tbar n_tilde a ↔
      ((∀ t ∈ Finset.Icc 1 Tbar, ∑ t' ∈ Finset.Icc 1 t,
        ∑ o ∈ Finset.Icc 1 O, a o t' * (memVolume s o : ℝ) ≤ (t : ℝ) * cap) ∧
        (∀ o ∈ Finset.Icc 1 O, ∑ t ∈ Finset.Icc 1 Tbar, a o t = (n_tilde o : ℝ)) ∧
        (∀ o ∈ Finset.Icc 1 O, ∀ t ∈ Finset.Icc 1 Tbar, 0 ≤ a o t)) := Iff.rfl

/-- Objective function `∑ o ∈ Icc 1 O, ∑ t ∈ Icc 1 Tbar, t * a_{o,t}` of the finish-time LP. -/
@[expose] def finishLPObjective (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) : ℝ :=
  ∑ o ∈ Finset.Icc 1 O, ∑ t ∈ Finset.Icc 1 Tbar, (t : ℝ) * a o t

lemma finishLPObjective_def (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) :
    finishLPObjective O Tbar a =
      ∑ o ∈ Finset.Icc 1 O, ∑ t ∈ Finset.Icc 1 Tbar, (t : ℝ) * a o t := rfl

/-- Optimality predicate for the finish-time LP relaxation. -/
@[expose] def IsFinishLPOptimal (s : ℕ) (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ)
    (a : ℕ → ℕ → ℝ) : Prop :=
  IsFinishLPFeasible s cap O Tbar n_tilde a ∧
    ∀ a', IsFinishLPFeasible s cap O Tbar n_tilde a' →
      finishLPObjective O Tbar a ≤ finishLPObjective O Tbar a'

lemma isFinishLPOptimal_def (s : ℕ) (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :
    IsFinishLPOptimal s cap O Tbar n_tilde a =
      (IsFinishLPFeasible s cap O Tbar n_tilde a ∧
        ∀ a', IsFinishLPFeasible s cap O Tbar n_tilde a' →
          finishLPObjective O Tbar a ≤ finishLPObjective O Tbar a') := rfl

@[simp, grind =]
lemma isFinishLPOptimal_iff (s : ℕ) (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :
    IsFinishLPOptimal s cap O Tbar n_tilde a ↔
      (IsFinishLPFeasible s cap O Tbar n_tilde a ∧
        ∀ a', IsFinishLPFeasible s cap O Tbar n_tilde a' →
          finishLPObjective O Tbar a ≤ finishLPObjective O Tbar a') := Iff.rfl

private lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i : Fin n, f (i.1 + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1))]
  exact Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ _ ↦ by simp) (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun _ _ ↦ rfl)

/-- Constraint matrix `A` representing `IsFinishLPFeasible` in inequality LP form `b ≤ A *ᵥ x`. -/
@[expose] noncomputable def finishLPMatrix (s O Tbar : ℕ) :
    Matrix (Fin Tbar ⊕ Fin O ⊕ Fin O) (Fin O × Fin Tbar) ℝ :=
  Matrix.of fun row col ↦ match row with
    | .inl ti => if col.2.1 ≤ ti.1 then -(memVolume s (col.1.1 + 1) : ℝ) else 0
    | .inr (.inl oi) => if col.1 = oi then 1 else 0
    | .inr (.inr oi) => if col.1 = oi then -1 else 0

/-- Right-hand side vector `b` representing `IsFinishLPFeasible` in inequality LP form. -/
@[expose] noncomputable def finishLPRHS (cap : ℝ) (O Tbar : ℕ) (n_tilde : ℕ → ℕ) :
    Fin Tbar ⊕ Fin O ⊕ Fin O → ℝ
  | .inl ti => -((ti.1 + 1 : ℕ) : ℝ) * cap
  | .inr (.inl oi) => (n_tilde (oi.1 + 1) : ℝ)
  | .inr (.inr oi) => -(n_tilde (oi.1 + 1) : ℝ)

/-- Objective cost vector `c` for `finishLPObjective` over `Fin O × Fin Tbar`. -/
@[expose] noncomputable def finishLPCost (O Tbar : ℕ) : Fin O × Fin Tbar → ℝ :=
  fun col ↦ ((col.2.1 + 1 : ℕ) : ℝ)

/-- Restrict `a : ℕ → ℕ → ℝ` to a finite vector on `Fin O × Fin Tbar`. -/
@[expose] def finishLPToVec (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) : Fin O × Fin Tbar → ℝ :=
  fun col ↦ a (col.1.1 + 1) (col.2.1 + 1)

/-- Embed a finite vector `x : Fin O × Fin Tbar → ℝ` into `ℕ → ℕ → ℝ`. -/
@[expose] def finishLPOfVec (O Tbar : ℕ) (x : Fin O × Fin Tbar → ℝ) (o t : ℕ) : ℝ :=
  if h : 1 ≤ o ∧ o ≤ O ∧ 1 ≤ t ∧ t ≤ Tbar
  then x (⟨o - 1, by omega⟩, ⟨t - 1, by omega⟩)
  else 0

@[simp]
lemma finishLPToVec_finishLPOfVec (O Tbar : ℕ) (x : Fin O × Fin Tbar → ℝ) :
    finishLPToVec O Tbar (finishLPOfVec O Tbar x) = x := by
  ext ⟨⟨oi, ho⟩, ⟨ti, ht⟩⟩; simp [finishLPToVec, finishLPOfVec, ho, ht]

/-- Equivalence between `finishLPObjective` and `finishLPCost ⬝ᵥ finishLPToVec`. -/
theorem finishLPObjective_eq_dotProduct (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) :
    finishLPObjective O Tbar a = finishLPCost O Tbar ⬝ᵥ finishLPToVec O Tbar a := by
  rw [finishLPObjective, dotProduct, Fintype.sum_prod_type,
    ← sum_fin_succ_eq_sum_Icc O (fun o ↦ ∑ t ∈ Finset.Icc 1 Tbar, (t : ℝ) * a o t)]
  refine Finset.sum_congr rfl (fun oi _ ↦ ?_)
  rw [← sum_fin_succ_eq_sum_Icc Tbar (fun t ↦ (t : ℝ) * a (oi.1 + 1) t)]
  simp [finishLPCost, finishLPToVec]

private lemma finishLPMatrix_mulVec_inl (s O Tbar : ℕ) (a : ℕ → ℕ → ℝ) (ti : Fin Tbar) :
    Matrix.mulVec (finishLPMatrix s O Tbar) (finishLPToVec O Tbar a) (.inl ti) =
      -∑ t' ∈ Finset.Icc 1 (ti.1 + 1), ∑ o ∈ Finset.Icc 1 O, a o t' * (memVolume s o : ℝ) := by
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.row_apply, finishLPMatrix, Matrix.of_apply, finishLPToVec]
  rw [← sum_fin_succ_eq_sum_Icc (ti.1 + 1)
    (fun t' ↦ ∑ o ∈ Finset.Icc 1 O, a o t' * (memVolume s o : ℝ)), ← Finset.sum_neg_distrib]
  have hsplit : (∑ ti' : Fin Tbar, ∑ oi : Fin O,
      (if ti'.1 ≤ ti.1 then -(memVolume s (oi.1 + 1) : ℝ) else 0) * a (oi.1 + 1) (ti'.1 + 1)) =
      ∑ ti' ∈ Finset.univ.filter (fun ti' : Fin Tbar ↦ ti'.1 ≤ ti.1),
        -∑ oi : Fin O, a (oi.1 + 1) (ti'.1 + 1) * (memVolume s (oi.1 + 1) : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun ti' _ ↦ ?_); split_ifs
    · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    · simp
  rw [hsplit]
  exact Finset.sum_bij
    (fun ti' hti' ↦ (⟨ti'.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hti').2⟩ : Fin (ti.1 + 1)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 ti.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp k.2)⟩,
      by ext; rfl⟩)
    (fun k _ ↦ congrArg Neg.neg
      (sum_fin_succ_eq_sum_Icc O (fun o ↦ a o (k.1 + 1) * (memVolume s o : ℝ))))

private lemma finishLPMatrix_mulVec_inr (s O Tbar : ℕ) (a : ℕ → ℕ → ℝ) (oi : Fin O) :
    Matrix.mulVec (finishLPMatrix s O Tbar) (finishLPToVec O Tbar a) (.inr (.inl oi)) =
      ∑ t ∈ Finset.Icc 1 Tbar, a (oi.1 + 1) t ∧
    Matrix.mulVec (finishLPMatrix s O Tbar) (finishLPToVec O Tbar a) (.inr (.inr oi)) =
      -∑ t ∈ Finset.Icc 1 Tbar, a (oi.1 + 1) t := by
  constructor <;>
  · rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.row_apply, finishLPMatrix, Matrix.of_apply, finishLPToVec, ite_mul,
      neg_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single oi (fun _ _ hne ↦ by simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ oi) hm)]
    simp [sum_fin_succ_eq_sum_Icc, Finset.sum_neg_distrib]

/-- Equivalence between `IsFinishLPFeasible` and `LinearProgramming.IsIneqPrimalFeasible`. -/
theorem isFinishLPFeasible_iff_isIneqPrimalFeasible (s : ℕ) (cap : ℝ) (O Tbar : ℕ)
    (n_tilde : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :
    IsFinishLPFeasible s cap O Tbar n_tilde a ↔
      IsIneqPrimalFeasible (finishLPMatrix s O Tbar) (finishLPRHS cap O Tbar n_tilde)
        (finishLPToVec O Tbar a) := by
  rw [isFinishLPFeasible_iff, isIneqPrimalFeasible_iff]
  have hNonneg : (∀ o ∈ Finset.Icc 1 O, ∀ t ∈ Finset.Icc 1 Tbar, 0 ≤ a o t) ↔
      ∀ col : Fin O × Fin Tbar, 0 ≤ finishLPToVec O Tbar a col := by
    refine ⟨fun h ⟨⟨oi, ho⟩, ⟨ti, ht⟩⟩ ↦ h _ (Finset.mem_Icc.mpr ⟨by omega, ho⟩)
      _ (Finset.mem_Icc.mpr ⟨by omega, ht⟩), fun h o ho t ht ↦ ?_⟩
    rw [Finset.mem_Icc] at ho ht
    have hcol := h (⟨o - 1, by omega⟩, ⟨t - 1, by omega⟩)
    have hoEq : o - 1 + 1 = o := by omega
    have htEq : t - 1 + 1 = t := by omega
    simpa [finishLPToVec, hoEq, htEq] using hcol
  refine ⟨fun ⟨hCap, hEq, hNn⟩ ↦ ⟨?_, hNonneg.mp hNn⟩, fun ⟨hVec, hNn⟩ ↦ ⟨?_, ?_, hNonneg.mpr hNn⟩⟩
  · rintro (ti | oi | oi)
    · have h := hCap (ti.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, ti.2⟩)
      change finishLPRHS cap O Tbar n_tilde (.inl ti) ≤
        Matrix.mulVec (finishLPMatrix s O Tbar) (finishLPToVec O Tbar a) (.inl ti)
      rw [finishLPMatrix_mulVec_inl]; simp only [finishLPRHS]; linarith
    · have h := hEq (oi.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, oi.2⟩)
      change finishLPRHS cap O Tbar n_tilde (.inr (.inl oi)) ≤
        Matrix.mulVec (finishLPMatrix s O Tbar) (finishLPToVec O Tbar a) (.inr (.inl oi))
      rw [(finishLPMatrix_mulVec_inr s O Tbar a oi).1]; simp only [finishLPRHS]; linarith
    · have h := hEq (oi.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, oi.2⟩)
      change finishLPRHS cap O Tbar n_tilde (.inr (.inr oi)) ≤
        Matrix.mulVec (finishLPMatrix s O Tbar) (finishLPToVec O Tbar a) (.inr (.inr oi))
      rw [(finishLPMatrix_mulVec_inr s O Tbar a oi).2]; simp only [finishLPRHS]; linarith
  · intro t ht; rw [Finset.mem_Icc] at ht
    have hrow := hVec (.inl ⟨t - 1, by omega⟩)
    rw [finishLPMatrix_mulVec_inl] at hrow; simp only [finishLPRHS] at hrow
    have htEq : t - 1 + 1 = t := by omega
    rw [htEq] at hrow; linarith
  · intro o ho; rw [Finset.mem_Icc] at ho
    have h1 := hVec (.inr (.inl ⟨o - 1, by omega⟩))
    have h2 := hVec (.inr (.inr ⟨o - 1, by omega⟩))
    rw [(finishLPMatrix_mulVec_inr s O Tbar a ⟨o - 1, by omega⟩).1] at h1
    rw [(finishLPMatrix_mulVec_inr s O Tbar a ⟨o - 1, by omega⟩).2] at h2
    simp only [finishLPRHS] at h1 h2
    have hoEq : o - 1 + 1 = o := by omega
    rw [hoEq] at h1 h2; linarith

/-- Equivalence between `IsFinishLPOptimal` and `LinearProgramming.IsIneqPrimalOptimal`. -/
theorem isFinishLPOptimal_iff_isIneqPrimalOptimal (s : ℕ) (cap : ℝ) (O Tbar : ℕ)
    (n_tilde : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :
    IsFinishLPOptimal s cap O Tbar n_tilde a ↔
      IsIneqPrimalOptimal (finishLPMatrix s O Tbar) (finishLPRHS cap O Tbar n_tilde)
        (finishLPCost O Tbar) (finishLPToVec O Tbar a) := by
  rw [isFinishLPOptimal_iff, isIneqPrimalOptimal_iff, isFinishLPFeasible_iff_isIneqPrimalFeasible]
  refine and_congr_right (fun _ ↦ ⟨fun h x' hx' ↦ ?_, fun h a' ha' ↦ ?_⟩)
  · have ha' : IsFinishLPFeasible s cap O Tbar n_tilde (finishLPOfVec O Tbar x') := by
      rw [isFinishLPFeasible_iff_isIneqPrimalFeasible, finishLPToVec_finishLPOfVec]; exact hx'
    have hle := h (finishLPOfVec O Tbar x') ha'
    rwa [finishLPObjective_eq_dotProduct, finishLPObjective_eq_dotProduct,
      finishLPToVec_finishLPOfVec] at hle
  · have hle := h (finishLPToVec O Tbar a')
      ((isFinishLPFeasible_iff_isIneqPrimalFeasible s cap O Tbar n_tilde a').mp ha')
    rwa [← finishLPObjective_eq_dotProduct, ← finishLPObjective_eq_dotProduct] at hle

private lemma sum_predHist_mul {ι : Type*} [Fintype ι] {O : ℕ} (key : ι → ℕ) (finish : ι → ℕ)
    (hiO : ∀ i : ι, key i ∈ Finset.Icc 1 O) (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ t' ∈ S, ∑ o ∈ Finset.Icc 1 O,
      ((Finset.univ.filter (fun i ↦ key i = o ∧ finish i = t')).card : ℝ) * g o) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ finish i ∈ S), g (key i) := by
  have hfiberO : ∀ t' : ℕ, (∑ o ∈ Finset.Icc 1 O,
      ((Finset.univ.filter (fun i ↦ key i = o ∧ finish i = t')).card : ℝ) * g o) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ finish i = t'), g (key i) := fun t' ↦ by
    have h1 : ∀ o : ℕ, ((Finset.univ.filter (fun i ↦ key i = o ∧ finish i = t')).card : ℝ) * g o =
        ∑ i ∈ (Finset.univ.filter (fun i ↦ finish i = t')).filter (fun i ↦ key i = o),
          g (key i) := fun o ↦ by
      have hf : Finset.univ.filter (fun i ↦ key i = o ∧ finish i = t') =
          (Finset.univ.filter (fun i ↦ finish i = t')).filter (fun i ↦ key i = o) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
      rw [← hf, Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.1]),
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun o _ ↦ h1 o)]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hiO i) (fun i ↦ g (key i))
  rw [Finset.sum_congr rfl (fun t' _ ↦ hfiberO t')]
  have hfT : ∀ t' ∈ S, Finset.univ.filter (fun i ↦ finish i = t') =
      (Finset.univ.filter (fun i ↦ finish i ∈ S)).filter (fun i ↦ finish i = t') :=
    fun t' ht' ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h ▸ ht', h⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl (fun t' ht' ↦ by rw [hfT t' ht'])]
  exact Finset.sum_fiberwise_of_maps_to (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i ↦ g (key i))

private lemma sum_memVolume_le_of_subset {ι : Type*} [Fintype ι] {M T : ℕ}
    {req : ι → KVRequest} {sched : KVSchedule ι} (hsched : IsFeasibleSchedule M req sched)
    (S : Finset ι) (hT : ∀ i ∈ S, sched.completion req i ≤ T) :
    ∑ i ∈ S, memVolume (req i).promptSize (req i).outputLen ≤ T * M := by
  calc ∑ i ∈ S, memVolume (req i).promptSize (req i).outputLen
      = ∑ i ∈ S, ∑ t ∈ Finset.Icc 1 T,
          (if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0) :=
          Finset.sum_congr rfl (fun i hi ↦ (sched.sum_active_mem_eq_memVolume req i (hT i hi)).symm)
    _ ≤ ∑ i : ι, ∑ t ∈ Finset.Icc 1 T,
          (if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ = ∑ t ∈ Finset.Icc 1 T, sched.memUsageAt req t := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun t _ ↦ (sched.memUsageAt_eq_sum_ite req t).symm)
    _ ≤ ∑ _t ∈ Finset.Icc 1 T, M := Finset.sum_le_sum (fun t _ ↦ hsched.2 t)
    _ = T * M := by simp

/-- Empirical completion histogram of any feasible schedule completing by `Tbar` is feasible for
the finish-time LP with capacity `M * α ^ 2` and objective `sched.totalLatency req`. -/
theorem IsFeasibleSchedule.to_isFinishLPFeasible {ι : Type*} [Fintype ι]
    {M s O Tbar : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    {sched : KVSchedule ι} (hsched : IsFeasibleSchedule M req sched)
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hO : ∀ i : ι, predOut i ≤ O)
    (hTbar : ∀ i : ι, sched.completion req i ≤ Tbar) :
    let a : ℕ → ℕ → ℝ := fun o t ↦
      ((Finset.univ.filter (fun i ↦ predOut i = o ∧ sched.completion req i = t)).card : ℝ)
    IsFinishLPFeasible s ((M : ℝ) * α ^ 2) O Tbar (predCount predOut) a ∧
      finishLPObjective O Tbar a = (sched.totalLatency req : ℝ) := by
  intro a
  have hiO : ∀ i : ι, predOut i ∈ Finset.Icc 1 O := fun i ↦
    Finset.mem_Icc.mpr ⟨le_trans (hpos i) (hpred i).1, hO i⟩
  have hiT : ∀ i : ι, sched.completion req i ∈ Finset.Icc 1 Tbar := fun i ↦ by
    have hp := hpos i; rw [Finset.mem_Icc, KVSchedule.completion_apply]; exact ⟨by omega, hTbar i⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t _
    rw [sum_predHist_mul predOut (sched.completion req) hiO (Finset.Icc 1 t)
      (fun o ↦ (memVolume s o : ℝ))]
    have hle_vol :
        (∑ i ∈ Finset.univ.filter (fun i ↦ sched.completion req i ∈ Finset.Icc 1 t),
          (memVolume s (predOut i) : ℝ)) ≤
        α ^ 2 * ∑ i ∈ Finset.univ.filter (fun i ↦ sched.completion req i ∈ Finset.Icc 1 t),
          (memVolume (req i).promptSize (req i).outputLen : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ ↦ by
        rw [hprompt i]; exact memVolume_le_sq_mul_memVolume (hpos i) (hpred i).2 hα)
    have hmem_vol :
        (∑ i ∈ Finset.univ.filter (fun i ↦ sched.completion req i ∈ Finset.Icc 1 t),
          (memVolume (req i).promptSize (req i).outputLen : ℝ)) ≤ (t : ℝ) * (M : ℝ) := by
      exact_mod_cast sum_memVolume_le_of_subset hsched _
        (fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).2).2)
    linarith [mul_le_mul_of_nonneg_left hmem_vol (sq_nonneg α)]
  · intro o _; dsimp only [a, predCount]; norm_cast
    have hf : ∀ t : ℕ, Finset.univ.filter (fun i ↦ predOut i = o ∧ sched.completion req i = t) =
        (Finset.univ.filter (fun i ↦ predOut i = o)).filter
          (fun i ↦ sched.completion req i = t) := fun t ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_congr rfl (fun t _ ↦ by rw [hf t])]
    exact (Finset.card_eq_sum_card_fiberwise (fun i _ ↦ hiT i)).symm
  · intro o _ t _; exact Nat.cast_nonneg _
  · dsimp only [finishLPObjective, a]; rw [Finset.sum_comm]
    have hterm : ∀ t : ℕ, (∑ o ∈ Finset.Icc 1 O, (t : ℝ) * ((Finset.univ.filter
        (fun i ↦ predOut i = o ∧ sched.completion req i = t)).card : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ sched.completion req i = t),
          (sched.completion req i : ℝ) := fun t ↦ by
      have h1 : (∑ o ∈ Finset.Icc 1 O, (t : ℝ) * ((Finset.univ.filter
          (fun i ↦ predOut i = o ∧ sched.completion req i = t)).card : ℝ)) =
          (t : ℝ) * ∑ t' ∈ ({t} : Finset ℕ), ∑ o ∈ Finset.Icc 1 O, ((Finset.univ.filter
            (fun i ↦ predOut i = o ∧ sched.completion req i = t')).card : ℝ) * 1 := by
        rw [Finset.sum_singleton, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      rw [h1, sum_predHist_mul predOut (sched.completion req) hiO {t} (fun _ ↦ 1)]
      simp only [Finset.mem_singleton, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl (fun t _ ↦ hterm t),
      Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hiT i) (fun i ↦ (sched.completion req i : ℝ)),
      KVSchedule.totalLatency_def]
    push_cast
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [KVSchedule.latency_apply, harr i, Nat.sub_zero])

end FinishLP

/-! ### Monotone Optimal LP Solution and Prefix Volume Claim (`claim:tStar`) -/

section MonotoneLP

/-- An LP solution `a` is inversion-free if whenever `1 ≤ o₁ < o₂ ≤ O` and `1 ≤ t₂ < t₁ ≤ Tbar`,
at least one of `a o₁ t₁` or `a o₂ t₂` vanishes. -/
@[expose] def IsInversionFree (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ o₁ o₂ t₁ t₂ : ℕ, 1 ≤ o₁ → o₁ < o₂ → o₂ ≤ O → 1 ≤ t₂ → t₂ < t₁ → t₁ ≤ Tbar →
    a o₁ t₁ = 0 ∨ a o₂ t₂ = 0

lemma isInversionFree_def (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) :
    IsInversionFree O Tbar a =
      (∀ o₁ o₂ t₁ t₂ : ℕ, 1 ≤ o₁ → o₁ < o₂ → o₂ ≤ O → 1 ≤ t₂ → t₂ < t₁ → t₁ ≤ Tbar →
        a o₁ t₁ = 0 ∨ a o₂ t₂ = 0) := rfl

@[simp, grind =]
lemma isInversionFree_iff (O Tbar : ℕ) (a : ℕ → ℕ → ℝ) :
    IsInversionFree O Tbar a ↔
      (∀ o₁ o₂ t₁ t₂ : ℕ, 1 ≤ o₁ → o₁ < o₂ → o₂ ≤ O → 1 ≤ t₂ → t₂ < t₁ → t₁ ≤ Tbar →
        a o₁ t₁ = 0 ∨ a o₂ t₂ = 0) := Iff.rfl

private lemma sum_point_indicator (S₁ S₂ : Finset ℕ) (o₀ t₀ : ℕ) (c : ℝ) :
    (∑ t' ∈ S₂, ∑ o ∈ S₁, if o = o₀ ∧ t' = t₀ then c else 0) =
      if o₀ ∈ S₁ ∧ t₀ ∈ S₂ then c else 0 := by
  by_cases h : o₀ ∈ S₁ ∧ t₀ ∈ S₂
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Finset.sum_eq_single t₀,
    Finset.sum_eq_single o₀]
    · simp
    · intro o _ hne; simp [hne]
    · exact fun hm ↦ absurd h.1 hm
    · intro t' _ hne; exact Finset.sum_eq_zero (fun o _ ↦ by simp [hne])
    · exact fun hm ↦ absurd h.2 hm
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
    exact Finset.sum_eq_zero (fun t' ht' ↦ Finset.sum_eq_zero (fun o ho ↦
      ite_eq_right_iff.mpr (fun ⟨hoEq, htEq⟩ ↦ absurd ⟨hoEq ▸ ho, htEq ▸ ht'⟩ h)))

private def swapPerturb (o₁ o₂ t₁ t₂ : ℕ) (δ : ℝ) (o t : ℕ) : ℝ :=
  (if o = o₁ ∧ t = t₂ then δ else 0) - (if o = o₁ ∧ t = t₁ then δ else 0) +
  (if o = o₂ ∧ t = t₁ then δ else 0) - (if o = o₂ ∧ t = t₂ then δ else 0)

private lemma ite_pair_mul (o₀ t₀ : ℕ) (δ : ℝ) (f : ℕ → ℕ → ℝ) (o t : ℕ) :
    (if o = o₀ ∧ t = t₀ then δ else 0) * f o t =
      if o = o₀ ∧ t = t₀ then δ * f o₀ t₀ else 0 := by
  split_ifs with h <;> simp [h]

private lemma sum_swapPerturb_mul (o₁ o₂ t₁ t₂ : ℕ) (δ : ℝ) (S₁ S₂ : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t' ∈ S₂, ∑ o ∈ S₁, swapPerturb o₁ o₂ t₁ t₂ δ o t' * f o t') =
      (if o₁ ∈ S₁ ∧ t₂ ∈ S₂ then δ * f o₁ t₂ else 0) -
      (if o₁ ∈ S₁ ∧ t₁ ∈ S₂ then δ * f o₁ t₁ else 0) +
      (if o₂ ∈ S₁ ∧ t₁ ∈ S₂ then δ * f o₂ t₁ else 0) -
      (if o₂ ∈ S₁ ∧ t₂ ∈ S₂ then δ * f o₂ t₂ else 0) := by
  have hexp : ∀ o t' : ℕ, swapPerturb o₁ o₂ t₁ t₂ δ o t' * f o t' =
      (if o = o₁ ∧ t' = t₂ then δ * f o₁ t₂ else 0) -
      (if o = o₁ ∧ t' = t₁ then δ * f o₁ t₁ else 0) +
      (if o = o₂ ∧ t' = t₁ then δ * f o₂ t₁ else 0) -
      (if o = o₂ ∧ t' = t₂ then δ * f o₂ t₂ else 0) := fun o t' ↦ by
    dsimp only [swapPerturb]
    rw [sub_mul, add_mul, sub_mul, ite_pair_mul, ite_pair_mul, ite_pair_mul, ite_pair_mul]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_point_indicator]

private lemma sum_add_swapPerturb_mul (S₁ S₂ : Finset ℕ) {o₁ o₂ t₁ t₂ : ℕ} (δ : ℝ)
    (ho₁ : o₁ ∈ S₁) (ho₂ : o₂ ∈ S₁) (ht₁ : t₁ ∈ S₂) (ht₂ : t₂ ∈ S₂) (a w : ℕ → ℕ → ℝ) :
    (∑ o ∈ S₁, ∑ t ∈ S₂, w o t * (a o t + swapPerturb o₁ o₂ t₁ t₂ δ o t)) =
      (∑ o ∈ S₁, ∑ t ∈ S₂, w o t * a o t) + δ * (w o₁ t₂ - w o₁ t₁ + w o₂ t₁ - w o₂ t₂) := by
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  have hadd : ∀ o t : ℕ, w o t * (a o t + swapPerturb o₁ o₂ t₁ t₂ δ o t) =
      w o t * a o t + swapPerturb o₁ o₂ t₁ t₂ δ o t * w o t := fun _ _ ↦ by ring
  simp_rw [hadd, Finset.sum_add_distrib]
  rw [sum_swapPerturb_mul o₁ o₂ t₁ t₂ δ S₁ S₂ w]
  simp only [ho₁, ho₂, ht₁, ht₂, and_self, ↓reduceIte]; ring

private lemma inversion_swap_strict_tiebreak {s O Tbar o₁ o₂ t₁ t₂ : ℕ} {cap : ℝ}
    {n_tilde : ℕ → ℕ} {a : ℕ → ℕ → ℝ} (ha : IsFinishLPFeasible s cap O Tbar n_tilde a)
    (ho1 : 1 ≤ o₁) (ho : o₁ < o₂) (ho2 : o₂ ≤ O) (ht2 : 1 ≤ t₂) (ht : t₂ < t₁) (ht1 : t₁ ≤ Tbar)
    (ha1 : 0 < a o₁ t₁) (ha2 : 0 < a o₂ t₂) :
    ∃ a' : ℕ → ℕ → ℝ, IsFinishLPFeasible s cap O Tbar n_tilde a' ∧
      finishLPObjective O Tbar a' = finishLPObjective O Tbar a ∧
      (∑ oi : Fin O, ∑ ti : Fin Tbar,
        ((O - (oi.1 + 1) : ℕ) : ℝ) * ((ti.1 + 1 : ℕ) : ℝ) * a' (oi.1 + 1) (ti.1 + 1)) <
      (∑ oi : Fin O, ∑ ti : Fin Tbar,
        ((O - (oi.1 + 1) : ℕ) : ℝ) * ((ti.1 + 1 : ℕ) : ℝ) * a (oi.1 + 1) (ti.1 + 1)) := by
  let δ : ℝ := min (a o₁ t₁) (a o₂ t₂)
  have hδ_pos : 0 < δ := lt_min ha1 ha2
  have hδ_le1 : δ ≤ a o₁ t₁ := min_le_left _ _
  have hδ_le2 : δ ≤ a o₂ t₂ := min_le_right _ _
  have hne_o : o₁ ≠ o₂ := Nat.ne_of_lt ho
  have hne_t : t₂ ≠ t₁ := Nat.ne_of_lt ht
  let corr := swapPerturb o₁ o₂ t₁ t₂ δ
  let a' : ℕ → ℕ → ℝ := fun o t ↦ a o t + corr o t
  have ho₁_mem : o₁ ∈ Finset.Icc 1 O := Finset.mem_Icc.mpr ⟨ho1, by omega⟩
  have ho₂_mem : o₂ ∈ Finset.Icc 1 O := Finset.mem_Icc.mpr ⟨by omega, ho2⟩
  have ht₁_mem : t₁ ∈ Finset.Icc 1 Tbar := Finset.mem_Icc.mpr ⟨by omega, ht1⟩
  have ht₂_mem : t₂ ∈ Finset.Icc 1 Tbar := Finset.mem_Icc.mpr ⟨ht2, by omega⟩
  refine ⟨a', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht'
    have hadd : ∀ o t' : ℕ, a' o t' * (memVolume s o : ℝ) =
        a o t' * (memVolume s o : ℝ) + corr o t' * (memVolume s o : ℝ) := fun o t' ↦ by
      dsimp only [a']; ring
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [sum_swapPerturb_mul o₁ o₂ t₁ t₂ δ (Finset.Icc 1 O) (Finset.Icc 1 t)
      (fun o _ ↦ (memVolume s o : ℝ))]
    have hvol : (memVolume s o₁ : ℝ) ≤ (memVolume s o₂ : ℝ) :=
      Nat.cast_le.mpr (memVolume_mono (le_of_lt ho))
    by_cases h1 : t₁ ∈ Finset.Icc 1 t
    · have h2 : t₂ ∈ Finset.Icc 1 t := by rw [Finset.mem_Icc] at h1 ⊢; omega
      simp only [ho₁_mem, ho₂_mem, h1, h2, and_self, ↓reduceIte]; linarith [ha.1 t ht']
    · by_cases h2 : t₂ ∈ Finset.Icc 1 t
      · simp only [ho₁_mem, ho₂_mem, h1, h2, and_self, and_false, ↓reduceIte]
        nlinarith [ha.1 t ht']
      · simp only [h1, h2, and_false, ↓reduceIte]; linarith [ha.1 t ht']
  · intro o ho_mem
    have hadd : ∀ t : ℕ, a' o t = a o t + ∑ _o' ∈ ({o} : Finset ℕ), corr _o' t * 1 := fun t ↦ by
      simp [a']
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [sum_swapPerturb_mul o₁ o₂ t₁ t₂ δ ({o} : Finset ℕ) (Finset.Icc 1 Tbar) (fun _ _ ↦ 1),
      ha.2.1 o ho_mem]
    simp only [Finset.mem_singleton, ht₁_mem, ht₂_mem, and_true, mul_one]; split_ifs <;> linarith
  · intro o ho_mem t ht_mem
    have hnn := ha.2.2 o ho_mem t ht_mem
    clear ha
    dsimp only [a', corr, swapPerturb]
    by_cases ho1' : o = o₁ <;> by_cases ho2' : o = o₂ <;>
      by_cases ht1' : t = t₁ <;> by_cases ht2' : t = t₂ <;> simp_all <;> linarith
  · rw [finishLPObjective, finishLPObjective,
      sum_add_swapPerturb_mul (Finset.Icc 1 O) (Finset.Icc 1 Tbar) δ ho₁_mem ho₂_mem ht₁_mem ht₂_mem
        a (fun _ t ↦ (t : ℝ))]
    ring
  · have hrewrite : ∀ f : ℕ → ℕ → ℝ, (∑ oi : Fin O, ∑ ti : Fin Tbar,
        ((O - (oi.1 + 1) : ℕ) : ℝ) * ((ti.1 + 1 : ℕ) : ℝ) * f (oi.1 + 1) (ti.1 + 1)) =
        ∑ o ∈ Finset.Icc 1 O, ∑ t ∈ Finset.Icc 1 Tbar, ((O - o : ℕ) : ℝ) * (t : ℝ) * f o t :=
      fun f ↦ by
        rw [← sum_fin_succ_eq_sum_Icc O (fun o ↦ ∑ t ∈ Finset.Icc 1 Tbar,
          ((O - o : ℕ) : ℝ) * (t : ℝ) * f o t)]
        exact Finset.sum_congr rfl (fun oi _ ↦ sum_fin_succ_eq_sum_Icc Tbar (fun t ↦
          ((O - (oi.1 + 1) : ℕ) : ℝ) * (t : ℝ) * f (oi.1 + 1) t))
    rw [hrewrite a', hrewrite a,
      sum_add_swapPerturb_mul (Finset.Icc 1 O) (Finset.Icc 1 Tbar) δ ho₁_mem ho₂_mem ht₁_mem ht₂_mem
        a (fun o t ↦ ((O - o : ℕ) : ℝ) * (t : ℝ)),
      Nat.cast_sub (by omega), Nat.cast_sub ho2]
    have hprod : 0 < δ * ((o₂ : ℝ) - o₁) * ((t₁ : ℝ) - t₂) :=
      mul_pos (mul_pos hδ_pos (sub_pos.mpr (Nat.cast_lt.mpr ho)))
        (sub_pos.mpr (Nat.cast_lt.mpr ht))
    linarith

/-- Whenever the finish-time LP admits a feasible solution `a₀`, there exists an optimal
solution `a*` (`IsFinishLPOptimal`) that is inversion-free (`IsInversionFree`). -/
theorem exists_monotone_isFinishLPOptimal {s O Tbar : ℕ} {cap : ℝ} {n_tilde : ℕ → ℕ}
    {a₀ : ℕ → ℕ → ℝ} (hfeas : IsFinishLPFeasible s cap O Tbar n_tilde a₀) :
    ∃ a : ℕ → ℕ → ℝ,
      IsFinishLPOptimal s cap O Tbar n_tilde a ∧ IsInversionFree O Tbar a := by
  let m := Fin Tbar ⊕ Fin O ⊕ Fin O
  let n := Fin O × Fin Tbar
  let A := finishLPMatrix s O Tbar
  let b := finishLPRHS cap O Tbar n_tilde
  let c₁ := finishLPCost O Tbar
  have hx₀ : IsIneqPrimalFeasible A b (finishLPToVec O Tbar a₀) :=
    (isFinishLPFeasible_iff_isIneqPrimalFeasible s cap O Tbar n_tilde a₀).mp hfeas
  have hbdd₁ : BddBelow ((c₁ ⬝ᵥ ·) '' {x : n → ℝ | IsIneqPrimalFeasible A b x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩
           exact Finset.sum_nonneg (fun col _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx.nonneg col))⟩
  obtain ⟨x₁, _, hx₁, _, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow ⟨_, hx₀⟩ hbdd₁
  let optVal : ℝ := c₁ ⬝ᵥ x₁
  let A' : Matrix (Option m) n ℝ := Matrix.of fun row col ↦
    match row with | none => -c₁ col | some row₀ => A row₀ col
  let b' : Option m → ℝ := fun row ↦ match row with | none => -optVal | some row₀ => b row₀
  have hfeas'_iff : ∀ x : n → ℝ,
      IsIneqPrimalFeasible A' b' x ↔ IsIneqPrimalFeasible A b x ∧ c₁ ⬝ᵥ x ≤ optVal := by
    intro x; rw [isIneqPrimalFeasible_iff, isIneqPrimalFeasible_iff, Option.forall]
    have hnone : b' none ≤ Matrix.mulVec A' x none ↔ c₁ ⬝ᵥ x ≤ optVal := by
      have hmv : Matrix.mulVec A' x none = -(c₁ ⬝ᵥ x) := by
        rw [Matrix.mulVec_apply, dotProduct, dotProduct, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun col _ ↦ by simp [A'])
      rw [hmv]; simp only [b']; constructor <;> intro h <;> linarith
    have hsome : (∀ row₀ : m, b' (some row₀) ≤ Matrix.mulVec A' x (some row₀)) ↔
        (∀ row₀ : m, b row₀ ≤ Matrix.mulVec A x row₀) :=
      forall_congr' (fun _ ↦ Iff.rfl)
    tauto
  have hx₁' : IsIneqPrimalFeasible A' b' x₁ :=
    (hfeas'_iff x₁).mpr ⟨hx₁.isIneqPrimalFeasible, le_rfl⟩
  let c₂ : n → ℝ := fun col ↦ ((O - (col.1.1 + 1) : ℕ) : ℝ) * ((col.2.1 + 1 : ℕ) : ℝ)
  have hbdd₂ : BddBelow ((c₂ ⬝ᵥ ·) '' {x : n → ℝ | IsIneqPrimalFeasible A' b' x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩
           exact Finset.sum_nonneg (fun col _ ↦
             mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hx.nonneg col))⟩
  obtain ⟨xStar, _, hxStar, _, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow ⟨x₁, hx₁'⟩ hbdd₂
  have hxStar_sub : IsIneqPrimalFeasible A b xStar ∧ c₁ ⬝ᵥ xStar ≤ optVal :=
    (hfeas'_iff xStar).mp hxStar.isIneqPrimalFeasible
  let aStar : ℕ → ℕ → ℝ := finishLPOfVec O Tbar xStar
  have haStar_vec : finishLPToVec O Tbar aStar = xStar := finishLPToVec_finishLPOfVec O Tbar xStar
  have haStar_opt : IsFinishLPOptimal s cap O Tbar n_tilde aStar := by
    rw [isFinishLPOptimal_iff_isIneqPrimalOptimal, haStar_vec]
    exact ⟨hxStar_sub.1, fun x' hx' ↦ hxStar_sub.2.trans (hx₁.le_dotProduct hx')⟩
  refine ⟨aStar, haStar_opt, ?_⟩
  intro o₁ o₂ t₁ t₂ ho1 ho ho2 ht2 ht ht1; by_contra hne; push Not at hne
  have ha1 : 0 < aStar o₁ t₁ := lt_of_le_of_ne (haStar_opt.1.2.2 o₁
    (Finset.mem_Icc.mpr ⟨ho1, by omega⟩) t₁ (Finset.mem_Icc.mpr ⟨by omega, ht1⟩)) (Ne.symm hne.1)
  have ha2 : 0 < aStar o₂ t₂ := lt_of_le_of_ne (haStar_opt.1.2.2 o₂
    (Finset.mem_Icc.mpr ⟨by omega, ho2⟩) t₂ (Finset.mem_Icc.mpr ⟨ht2, by omega⟩)) (Ne.symm hne.2)
  obtain ⟨a', ha'Feas, ha'Obj, ha'Tie⟩ :=
    inversion_swap_strict_tiebreak haStar_opt.1 ho1 ho ho2 ht2 ht ht1 ha1 ha2
  have hx'_feas : IsIneqPrimalFeasible A' b' (finishLPToVec O Tbar a') := by
    rw [hfeas'_iff]
    refine ⟨(isFinishLPFeasible_iff_isIneqPrimalFeasible s cap O Tbar n_tilde a').mp ha'Feas, ?_⟩
    rw [← finishLPObjective_eq_dotProduct, ha'Obj, finishLPObjective_eq_dotProduct, haStar_vec]
    exact hxStar_sub.2
  have hle_tie := hxStar.le_dotProduct hx'_feas
  have hdot_eq : ∀ f : ℕ → ℕ → ℝ, c₂ ⬝ᵥ finishLPToVec O Tbar f = ∑ oi : Fin O, ∑ ti : Fin Tbar,
      ((O - (oi.1 + 1) : ℕ) : ℝ) * ((ti.1 + 1 : ℕ) : ℝ) * f (oi.1 + 1) (ti.1 + 1) := by
    intro f; rw [dotProduct, Fintype.sum_prod_type]; simp [c₂, finishLPToVec]
  rw [hdot_eq a', ← haStar_vec, hdot_eq aStar] at hle_tie; linarith

/-- Earliest completion round `t^*_o ∈ Icc 1 Tbar` with positive weight `0 < a o t`, or `Tbar + 1`
if `a o t = 0` for all `t ∈ Icc 1 Tbar`. -/
@[expose] noncomputable def firstFinishTime (Tbar : ℕ) (a : ℕ → ℕ → ℝ) (o : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ((Finset.Icc 1 Tbar).filter (fun t ↦ 0 < a o t)).Nonempty
  then ((Finset.Icc 1 Tbar).filter (fun t ↦ 0 < a o t)).min' h
  else Tbar + 1

lemma firstFinishTime_def (Tbar : ℕ) (a : ℕ → ℕ → ℝ) (o : ℕ) :
    firstFinishTime Tbar a o =
      let _ := Classical.propDecidable
      if h : ((Finset.Icc 1 Tbar).filter (fun t ↦ 0 < a o t)).Nonempty
      then ((Finset.Icc 1 Tbar).filter (fun t ↦ 0 < a o t)).min' h
      else Tbar + 1 := rfl

lemma one_le_firstFinishTime (Tbar : ℕ) (a : ℕ → ℕ → ℝ) (o : ℕ) :
    1 ≤ firstFinishTime Tbar a o := by
  classical
  dsimp only [firstFinishTime]; split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · omega

lemma firstFinishTime_le_succ (Tbar : ℕ) (a : ℕ → ℕ → ℝ) (o : ℕ) :
    firstFinishTime Tbar a o ≤ Tbar + 1 := by
  classical
  dsimp only [firstFinishTime]; split_ifs with h
  · have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2; omega
  · exact le_rfl

lemma firstFinishTime_mem_Icc_and_pos_of_le {Tbar : ℕ} {a : ℕ → ℕ → ℝ} {o : ℕ}
    (hle : firstFinishTime Tbar a o ≤ Tbar) :
    firstFinishTime Tbar a o ∈ Finset.Icc 1 Tbar ∧ 0 < a o (firstFinishTime Tbar a o) := by
  classical
  dsimp only [firstFinishTime] at hle ⊢; split_ifs at hle ⊢ with h
  · exact Finset.mem_filter.mp (Finset.min'_mem _ h)
  · omega

lemma eq_zero_of_lt_firstFinishTime {Tbar t : ℕ} {a : ℕ → ℕ → ℝ} {o : ℕ}
    (hnn : ∀ t' ∈ Finset.Icc 1 Tbar, 0 ≤ a o t')
    (ht : t ∈ Finset.Icc 1 Tbar) (hlt : t < firstFinishTime Tbar a o) : a o t = 0 := by
  classical
  by_contra hne
  have hmem : t ∈ (Finset.Icc 1 Tbar).filter (fun t' ↦ 0 < a o t') :=
    Finset.mem_filter.mpr ⟨ht, lt_of_le_of_ne (hnn t ht) (Ne.symm hne)⟩
  have hle : firstFinishTime Tbar a o ≤ t := by
    dsimp only [firstFinishTime]; split_ifs with h
    · exact Finset.min'_le _ t hmem
    · exact absurd ⟨t, hmem⟩ h
  omega

private lemma sum_memVolume_le_of_vanish_after {s O Tbar o T' : ℕ} {cap : ℝ}
    {n_tilde : ℕ → ℕ} {a : ℕ → ℕ → ℝ} (ha : IsFinishLPFeasible s cap O Tbar n_tilde a)
    (hoO : o ≤ O) (hT' : T' ≤ Tbar)
    (hvan : ∀ o' ∈ Finset.Icc 1 o, ∀ t' ∈ Finset.Icc 1 Tbar, T' < t' → a o' t' = 0) :
    ∑ o' ∈ Finset.Icc 1 o, (n_tilde o' : ℝ) * (memVolume s o' : ℝ) ≤ (T' : ℝ) * cap := by
  by_cases hT0 : T' = 0
  · subst hT0
    have hzero : ∀ o' ∈ Finset.Icc 1 o, (n_tilde o' : ℝ) * (memVolume s o' : ℝ) = 0 :=
      fun o' ho' ↦ by
      have hsum0 : (n_tilde o' : ℝ) = 0 := by
        rw [← ha.2.1 o' (by rw [Finset.mem_Icc] at ho' ⊢; omega)]
        exact Finset.sum_eq_zero (fun t' ht' ↦ hvan o' ho' t' ht' (Finset.mem_Icc.mp ht').1)
      rw [hsum0, zero_mul]
    rw [Finset.sum_eq_zero hzero]; simp
  · have hrow : ∀ o' ∈ Finset.Icc 1 o, (n_tilde o' : ℝ) = ∑ t' ∈ Finset.Icc 1 T', a o' t' := by
      intro o' ho'; rw [← ha.2.1 o' (by rw [Finset.mem_Icc] at ho' ⊢; omega)]; symm
      refine Finset.sum_subset (fun t' ht' ↦ by rw [Finset.mem_Icc] at ht' ⊢; omega)
        (fun t' ht' hnot ↦ ?_)
      rw [Finset.mem_Icc] at ht' hnot; exact hvan o' ho' t' (Finset.mem_Icc.mpr ht') (by omega)
    calc ∑ o' ∈ Finset.Icc 1 o, (n_tilde o' : ℝ) * (memVolume s o' : ℝ)
        = ∑ o' ∈ Finset.Icc 1 o, (∑ t' ∈ Finset.Icc 1 T', a o' t') * (memVolume s o' : ℝ) :=
          Finset.sum_congr rfl (fun o' ho' ↦ by rw [hrow o' ho'])
      _ = ∑ t' ∈ Finset.Icc 1 T', ∑ o' ∈ Finset.Icc 1 o, a o' t' * (memVolume s o' : ℝ) := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ ∑ t' ∈ Finset.Icc 1 T', ∑ o' ∈ Finset.Icc 1 O, a o' t' * (memVolume s o' : ℝ) :=
          Finset.sum_le_sum (fun t' ht' ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (fun o' ho' ↦ by rw [Finset.mem_Icc] at ho' ⊢; omega)
            (fun o' ho' _ ↦ mul_nonneg (ha.2.2 o' ho' t'
              (by rw [Finset.mem_Icc] at ht' ⊢; omega)) (Nat.cast_nonneg _)))
      _ ≤ (T' : ℝ) * cap := ha.1 T' (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hT0, hT'⟩)

private lemma sum_memVolume_le_succ_cap {s O Tbar o : ℕ} {cap : ℝ}
    {n_tilde : ℕ → ℕ} {a : ℕ → ℕ → ℝ} (ha : IsFinishLPFeasible s cap O Tbar n_tilde a)
    (hcap : 0 ≤ cap) (hoO : o ≤ O) :
    ∑ o' ∈ Finset.Icc 1 o, (n_tilde o' : ℝ) * (memVolume s o' : ℝ) ≤
      ((Tbar + 1 : ℕ) : ℝ) * cap :=
  (sum_memVolume_le_of_vanish_after ha hoO le_rfl
    (fun _ _ _t' ht' hlt ↦ absurd (Finset.mem_Icc.mp ht').2 (not_le_of_gt hlt))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ Tbar)) hcap)

/-- **Claim `claim:tStar` (`Stochastic2.tex:229-240`, `robustUBApp.tex:130-141`)**: for any
inversion-free feasible LP solution `a*` and `o < O`, the total weighted volume of predicted
output lengths `≤ o` is bounded by `firstFinishTime Tbar a* (o + 1) * cap`. -/
theorem claim_tStar {s O Tbar o : ℕ} {cap : ℝ} {n_tilde : ℕ → ℕ} {a : ℕ → ℕ → ℝ}
    (ha : IsFinishLPFeasible s cap O Tbar n_tilde a) (hcap : 0 ≤ cap)
    (hinv : IsInversionFree O Tbar a) (hoO : o < O) :
    ∑ o' ∈ Finset.Icc 1 o, (n_tilde o' : ℝ) * (memVolume s o' : ℝ) ≤
      (firstFinishTime Tbar a (o + 1) : ℝ) * cap := by
  by_cases hle : firstFinishTime Tbar a (o + 1) ≤ Tbar
  · obtain ⟨htMem, htPos⟩ := firstFinishTime_mem_Icc_and_pos_of_le hle
    rw [Finset.mem_Icc] at htMem
    refine sum_memVolume_le_of_vanish_after ha (le_of_lt hoO) hle (fun o' ho' t' ht' hlt ↦ ?_)
    rw [Finset.mem_Icc] at ho' ht'
    exact (hinv o' (o + 1) t' (firstFinishTime Tbar a (o + 1))
      ho'.1 (by omega) (by omega) htMem.1 hlt ht'.2).resolve_right (ne_of_gt htPos)
  · have hsucc : firstFinishTime Tbar a (o + 1) = Tbar + 1 := by
      have hle' := firstFinishTime_le_succ Tbar a (o + 1); omega
    rw [hsucc]; exact sum_memVolume_le_succ_cap ha hcap (le_of_lt hoO)

/-- Top boundary case (`o = O`) of `claim:tStar` bounded by `(Tbar + 1) * cap`. -/
theorem claim_tStar_top {s O Tbar : ℕ} {cap : ℝ} {n_tilde : ℕ → ℕ} {a : ℕ → ℕ → ℝ}
    (ha : IsFinishLPFeasible s cap O Tbar n_tilde a) (hcap : 0 ≤ cap) :
    ∑ o' ∈ Finset.Icc 1 O, (n_tilde o' : ℝ) * (memVolume s o' : ℝ) ≤
      ((Tbar + 1 : ℕ) : ℝ) * cap :=
  sum_memVolume_le_succ_cap ha hcap le_rfl

end MonotoneLP

/-! ### Direct Schedule Lower Bounds and Main LP Lower Bounds (`lemma:LBOPT2` & `lemma:LBOPT`) -/

section LatencyLowerBounds

private lemma exists_sorted_enumeration {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    ∃ g : Fin S.card → ι, (∀ k : Fin S.card, g k ∈ S) ∧ Function.Injective g ∧ Monotone (f ∘ g) ∧
      (∑ k : Fin S.card, f (g k)) = ∑ i ∈ S, f i := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset ι, S.card = n → ∃ g : Fin n → ι,
      (∀ k : Fin n, g k ∈ S) ∧ Function.Injective g ∧ Monotone (f ∘ g) ∧
      (∑ k : Fin n, f (g k)) = ∑ i ∈ S, f i from h S.card S rfl
  intro n; induction n with
  | zero =>
    intro S hS; rw [Finset.card_eq_zero.mp hS]
    exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩
  | succ k ih =>
    intro S hS
    obtain ⟨i₀, hi₀S, hi₀Min⟩ := Finset.exists_min_image S f (Finset.card_pos.mp (by omega))
    obtain ⟨g', hg'S, hg'Inj, hg'Mono, hg'Sum⟩ :=
      ih (S.erase i₀) (by rw [Finset.card_erase_of_mem hi₀S, hS]; simp)
    refine ⟨Fin.cases i₀ g', Fin.cases hi₀S (fun j ↦ Finset.erase_subset i₀ S (hg'S j)), ?_, ?_, ?_⟩
    · intro a b hab
      refine Fin.cases (fun b ↦ Fin.cases (fun _ ↦ rfl) (fun j hEq ↦ by
        simp only [Fin.cases_zero, Fin.cases_succ] at hEq
        exact absurd (hEq ▸ hg'S j) (Finset.notMem_erase i₀ S)) b)
        (fun a' b ↦ Fin.cases (fun hEq ↦ by
          simp only [Fin.cases_succ, Fin.cases_zero] at hEq
          exact absurd (hEq.symm ▸ hg'S a') (Finset.notMem_erase i₀ S))
          (fun b' hEq ↦ by
            simp only [Fin.cases_succ] at hEq; exact congrArg Fin.succ (hg'Inj hEq)) b)
        a b hab
    · intro a b hab
      refine Fin.cases (fun b _ ↦
        Fin.cases le_rfl (fun j ↦ hi₀Min (g' j) (Finset.erase_subset i₀ S (hg'S j))) b)
        (fun a' b hab ↦ Fin.cases (fun h0 ↦ absurd h0 (Nat.not_lt_zero _))
          (fun b' hlt ↦ hg'Mono (Fin.succ_le_succ_iff.mp hlt)) b hab) a b hab
    · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
      rw [hg'Sum, Finset.add_sum_erase S f hi₀S]

private lemma two_mul_sum_fin_succ (n : ℕ) : 2 * (∑ k : Fin n, (k.1 + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith

/-- Quadratic diagonal schedule lower bound (`eq:LBOPT2`, `eq:LBOPT22`). -/
theorem IsFeasibleSchedule.sum_sq_predCount_mul_memVolume_le {ι : Type*} [Fintype ι]
    {M s O : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    {sched : KVSchedule ι} (hsched : IsFeasibleSchedule M req sched)
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hO : ∀ i : ι, predOut i ≤ O) :
    (1 / (4 * (M : ℝ) * α ^ 2)) *
      ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) ^ 2 * (memVolume s o : ℝ) ≤
      (sched.totalLatency req : ℝ) := by
  classical
  have hiO : ∀ i : ι, predOut i ∈ Finset.Icc 1 O := fun i ↦
    Finset.mem_Icc.mpr ⟨le_trans (hpos i) (hpred i).1, hO i⟩
  have hgroup : ∀ o ∈ Finset.Icc 1 O,
      (predCount predOut o : ℝ) ^ 2 * (memVolume s o : ℝ) ≤
        4 * ((M : ℝ) * α ^ 2) *
          ∑ i ∈ Finset.univ.filter (fun i ↦ predOut i = o), (sched.completion req i : ℝ) := by
    intro o _
    let Uo : Finset ι := Finset.univ.filter (fun i ↦ predOut i = o)
    obtain ⟨g, hgU, hgInj, hgMono, hgSum⟩ :=
      exists_sorted_enumeration Uo (sched.completion req)
    have hk_bound : ∀ k : Fin Uo.card, ((k.1 + 1 : ℕ) : ℝ) * (memVolume s o : ℝ) ≤
        ((M : ℝ) * α ^ 2) * (sched.completion req (g k) : ℝ) := by
      intro k
      let Tk : Finset (Fin Uo.card) := Finset.univ.filter (fun j ↦ j ≤ k)
      have hTk_card : Tk.card = k.1 + 1 := by
        trans (Finset.univ : Finset (Fin (k.1 + 1))).card
        · exact Finset.card_bij
            (fun j hj ↦ (⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (k.1 + 1)))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun m _ ↦ ⟨⟨m.1, Nat.lt_of_lt_of_le m.2 k.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp m.2)⟩,
              by ext; rfl⟩)
        · simp
      have hvol_le : ((k.1 + 1 : ℕ) : ℝ) * (memVolume s o : ℝ) ≤
          α ^ 2 * ∑ j ∈ Tk, (memVolume (req (g j)).promptSize (req (g j)).outputLen : ℝ) := by
        rw [← hTk_card, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ ↦ by
          rw [← (Finset.mem_filter.mp (hgU j)).2, ← hprompt (g j)]
          exact memVolume_le_sq_mul_memVolume (hpos (g j)) (hpred (g j)).2 hα)
      have hmem_le : (∑ j ∈ Tk, memVolume (req (g j)).promptSize (req (g j)).outputLen) ≤
          sched.completion req (g k) * M := by
        rw [← Finset.sum_image (f := fun i ↦ memVolume (req i).promptSize (req i).outputLen)
          (fun a _ b _ hab ↦ hgInj hab)]
        exact sum_memVolume_le_of_subset hsched (Tk.image g) (fun i hi ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
          exact hgMono (Finset.mem_filter.mp hj).2)
      have hmemR : (∑ j ∈ Tk, (memVolume (req (g j)).promptSize (req (g j)).outputLen : ℝ)) ≤
          (sched.completion req (g k) : ℝ) * (M : ℝ) := by exact_mod_cast hmem_le
      have hmul := mul_le_mul_of_nonneg_left hmemR (sq_nonneg α); linarith
    have hsum_k := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hk_bound k)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_k
    have htri : (Uo.card : ℝ) ^ 2 ≤ 4 * ∑ k : Fin Uo.card, ((k.1 + 1 : ℕ) : ℝ) := by
      have hnat : Uo.card ^ 2 ≤ 4 * ∑ k : Fin Uo.card, (k.1 + 1) := by
        have h2 := two_mul_sum_fin_succ Uo.card; rw [sq]; nlinarith
      exact_mod_cast hnat
    have hstep1 := mul_le_mul_of_nonneg_right htri (Nat.cast_nonneg (memVolume s o))
    have h4 : 4 * ((∑ k : Fin Uo.card, ((k.1 + 1 : ℕ) : ℝ)) * (memVolume s o : ℝ)) ≤
        4 * (((M : ℝ) * α ^ 2) * ∑ k : Fin Uo.card, (sched.completion req (g k) : ℝ)) := by
      linarith
    have hsum_eq : (∑ k : Fin Uo.card, (sched.completion req (g k) : ℝ)) =
        ∑ i ∈ Uo, (sched.completion req i : ℝ) := by exact_mod_cast hgSum
    rw [hsum_eq] at h4
    have hcardR : (Uo.card : ℝ) = (predCount predOut o : ℝ) := rfl
    rw [← hcardR]; linarith
  have hsum_all := Finset.sum_le_sum hgroup
  rw [← Finset.mul_sum] at hsum_all
  have hlat : (∑ o ∈ Finset.Icc 1 O,
      ∑ i ∈ Finset.univ.filter (fun i ↦ predOut i = o), (sched.completion req i : ℝ)) =
      (sched.totalLatency req : ℝ) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hiO i)
      (fun i ↦ (sched.completion req i : ℝ)), KVSchedule.totalLatency_def]
    push_cast
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [KVSchedule.latency_apply, harr i, Nat.sub_zero])
  rw [hlat] at hsum_all
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hαpos : (0 : ℝ) < α := lt_of_lt_of_le zero_lt_one hα
  have hdenom : (0 : ℝ) < 4 * (M : ℝ) * α ^ 2 := by positivity
  rw [one_div, inv_mul_le_iff₀ hdenom]; linarith

/-- Processing-time schedule lower bound: `totalLatency ≥ ∑ o ∈ Icc 1 O, predCount predOut o *
(o / α)`. -/
theorem KVSchedule.sum_predCount_mul_div_le {ι : Type*} [Fintype ι]
    {O : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ} (sched : KVSchedule ι)
    (harr : ∀ i : ι, (req i).arrival = 0) (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hO : ∀ i : ι, predOut i ≤ O) :
    ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * ((o : ℝ) / α) ≤
      (sched.totalLatency req : ℝ) := by
  have hiO : ∀ i : ι, predOut i ∈ Finset.Icc 1 O := fun i ↦
    Finset.mem_Icc.mpr ⟨le_trans (hpos i) (hpred i).1, hO i⟩
  have hαpos : (0 : ℝ) < α := lt_of_lt_of_le zero_lt_one hα
  have hterm : ∀ o : ℕ, (predCount predOut o : ℝ) * ((o : ℝ) / α) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ predOut i = o), ((predOut i : ℝ) / α) := fun o ↦ by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul, predCount_apply]
  rw [Finset.sum_congr rfl (fun o _ ↦ hterm o),
    Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hiO i) (fun i ↦ (predOut i : ℝ) / α),
    KVSchedule.totalLatency_def]
  push_cast
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  rw [div_le_iff₀ hαpos]
  have hp : ((req i).outputLen : ℝ) ≤ (sched.latency req i : ℝ) := by
    rw [KVSchedule.latency_apply, KVSchedule.completion_apply, harr i, Nat.sub_zero]
    exact_mod_cast Nat.le_add_left (req i).outputLen (sched.start i)
  exact (hpred i).2.trans
    (by rw [mul_comm α]; exact mul_le_mul_of_nonneg_right hp (le_of_lt hαpos))

/-- Processing-time lower bound on `optLatency`: `optLatency M req ≥ ∑ o ∈ Icc 1 O,
predCount predOut o * (o / α)`. -/
theorem optLatency_sum_predCount_mul_div_le {ι : Type*} [Fintype ι]
    {M O : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hpeak : ∀ i : ι, (req i).peakMem ≤ M) (hO : ∀ i : ι, predOut i ≤ O) :
    ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * ((o : ℝ) / α) ≤
      (optLatency M req : ℝ) := by
  obtain ⟨sched, _, hopt⟩ := exists_opt_schedule (exists_isFeasibleSchedule_of_peak_le hpeak)
  rw [← hopt]; exact sched.sum_predCount_mul_div_le harr hpos hpred hα hO

private theorem totalLatency_lower_bound_robust {ι : Type*} [Fintype ι]
    {M s O : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    {sched : KVSchedule ι} (hsched : IsFeasibleSchedule M req sched)
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hO : ∀ i : ι, predOut i ≤ O) :
    (1 / (6 * (M : ℝ) * α ^ 2)) *
      ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
        ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) +
    (1 / (6 * α)) *
      ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ) ≤
      (sched.totalLatency req : ℝ) := by
  let Tbar : ℕ := Finset.univ.sup (fun i ↦ sched.completion req i)
  have hTbar : ∀ i : ι, sched.completion req i ≤ Tbar := fun i ↦
    Finset.le_sup (f := fun j ↦ sched.completion req j) (Finset.mem_univ i)
  obtain ⟨ha₀Feas, ha₀Obj⟩ := hsched.to_isFinishLPFeasible harr hprompt hpos hpred hα hO hTbar
  obtain ⟨aStar, haStarOpt, haStarInv⟩ := exists_monotone_isFinishLPOptimal ha₀Feas
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hαpos : (0 : ℝ) < α := lt_of_lt_of_le zero_lt_one hα
  have hcap : 0 ≤ (M : ℝ) * α ^ 2 := by positivity
  have hcap_pos : 0 < (M : ℝ) * α ^ 2 := by positivity
  have hLP_le : finishLPObjective O Tbar aStar ≤ (sched.totalLatency req : ℝ) := by
    rw [← ha₀Obj]; exact haStarOpt.2 _ ha₀Feas
  have htStar_le : (∑ o ∈ Finset.Icc 1 O,
      (predCount predOut o : ℝ) * (firstFinishTime Tbar aStar o : ℝ)) ≤
      finishLPObjective O Tbar aStar := by
    rw [finishLPObjective]; refine Finset.sum_le_sum (fun o ho ↦ ?_)
    by_cases hle : firstFinishTime Tbar aStar o ≤ Tbar
    · rw [← haStarOpt.1.2.1 o ho, Finset.sum_mul]; refine Finset.sum_le_sum (fun t ht ↦ ?_)
      by_cases hlt : t < firstFinishTime Tbar aStar o
      · simp [eq_zero_of_lt_firstFinishTime (haStarOpt.1.2.2 o ho) ht hlt]
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_of_not_lt hlt)) (haStarOpt.1.2.2 o ho t ht)
    · have hsucc : firstFinishTime Tbar aStar o = Tbar + 1 := by
        have hle' := firstFinishTime_le_succ Tbar aStar o; omega
      have hn0 : (predCount predOut o : ℝ) = 0 := by
        rw [← haStarOpt.1.2.1 o ho]
        exact Finset.sum_eq_zero (fun t ht ↦ eq_zero_of_lt_firstFinishTime (haStarOpt.1.2.2 o ho) ht
          (by rw [hsucc]; exact Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2))
      rw [hn0, zero_mul]
      exact Finset.sum_nonneg
        (fun t ht ↦ mul_nonneg (Nat.cast_nonneg _) (haStarOpt.1.2.2 o ho t ht))
  have hclaim_sum : (∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
      ∑ o' ∈ Finset.Icc 1 (o - 1), (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) ≤
      ((M : ℝ) * α ^ 2) * ∑ o ∈ Finset.Icc 1 O,
        (predCount predOut o : ℝ) * (firstFinishTime Tbar aStar o : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun o ho ↦ ?_); rw [Finset.mem_Icc] at ho
    have hcl := claim_tStar haStarOpt.1 hcap haStarInv (by omega : o - 1 < O)
    have hoEq : o - 1 + 1 = o := by omega
    rw [hoEq] at hcl
    have hmul := mul_le_mul_of_nonneg_left hcl (Nat.cast_nonneg (predCount predOut o)); linarith
  let S₁ : ℝ := ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
    ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)
  let S₂ : ℝ := ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) ^ 2 * (memVolume s o : ℝ)
  let S₃ : ℝ := ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ)
  have hS₁_split : (∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
      ∑ o' ∈ Finset.Icc 1 (o - 1), (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) =
        S₁ - S₂ := by
    have hterm : ∀ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
        (∑ o' ∈ Finset.Icc 1 (o - 1), (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) =
        (predCount predOut o : ℝ) *
          (∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) -
        (predCount predOut o : ℝ) ^ 2 * (memVolume s o : ℝ) := fun o ho ↦ by
      rw [Finset.mem_Icc] at ho
      have hIcc : Finset.Icc 1 o = insert o (Finset.Icc 1 (o - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (fun hm ↦ by rw [Finset.mem_Icc] at hm; omega)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hS₁_le : S₁ - S₂ ≤ ((M : ℝ) * α ^ 2) * finishLPObjective O Tbar aStar := by
    rw [← hS₁_split]; exact hclaim_sum.trans (mul_le_mul_of_nonneg_left htStar_le hcap)
  have hIneq1 : S₁ - S₂ ≤ ((M : ℝ) * α ^ 2) * (sched.totalLatency req : ℝ) :=
    hS₁_le.trans (mul_le_mul_of_nonneg_left hLP_le hcap)
  have hIneq2 : S₂ ≤ 4 * ((M : ℝ) * α ^ 2) * (sched.totalLatency req : ℝ) := by
    have hquad := hsched.sum_sq_predCount_mul_memVolume_le harr hprompt hpos hpred hα hM hO
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 4 * (M : ℝ) * α ^ 2)] at hquad
    linarith
  have hIneq3 : S₃ ≤ α * (sched.totalLatency req : ℝ) := by
    have hproc := sched.sum_predCount_mul_div_le harr hpos hpred hα hO
    have hS₃_eq : S₃ = α * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * ((o : ℝ) / α) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun o _ ↦ by field_simp)
    rw [hS₃_eq]; exact mul_le_mul_of_nonneg_left hproc (le_of_lt hαpos)
  have hS₁ : S₁ ≤ 5 * ((M : ℝ) * α ^ 2) * (sched.totalLatency req : ℝ) := by linarith
  have hA : (1 / (6 * (M : ℝ) * α ^ 2)) * S₁ ≤ (5 / 6) * (sched.totalLatency req : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (M : ℝ) * α ^ 2)]
    linarith
  have hB : (1 / (6 * α)) * S₃ ≤ (1 / 6) * (sched.totalLatency req : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 6 * α)]
    linarith
  change (1 / (6 * (M : ℝ) * α ^ 2)) * S₁ + (1 / (6 * α)) * S₃ ≤ (sched.totalLatency req : ℝ)
  linarith

/-- **Lemma `lemma:LBOPT2` (`robustUBApp.tex:106-169`)**: hindsight optimal latency lower bound
under bounded prediction errors `o_i ≤ predOut i ≤ α * o_i` (`α ≥ 1`). -/
theorem optLatency_lower_bound_robust {ι : Type*} [Fintype ι]
    {M s O : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hpeak : ∀ i : ι, (req i).peakMem ≤ M)
    (hO : ∀ i : ι, predOut i ≤ O) :
    (1 / (6 * (M : ℝ) * α ^ 2)) *
      ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
        ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) +
    (1 / (6 * α)) *
      ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ) ≤
      (optLatency M req : ℝ) := by
  obtain ⟨sched, hsched, hopt⟩ := exists_opt_schedule (exists_isFeasibleSchedule_of_peak_le hpeak)
  rw [← hopt]; exact totalLatency_lower_bound_robust hsched harr hprompt hpos hpred hα hM hO

/-- **Lemma `lemma:LBOPT` (`Stochastic2.tex:201-268`)**: exact-prediction hindsight optimal latency
lower bound obtained by instantiating `optLatency_lower_bound_robust` with `predOut i = (req
i).outputLen` and `α = 1`. -/
theorem optLatency_lower_bound_exact {ι : Type*} [Fintype ι]
    {M s O : ℕ} {req : ι → KVRequest}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen) (hM : 1 ≤ M)
    (hpeak : ∀ i : ι, (req i).peakMem ≤ M) (hO : ∀ i : ι, (req i).outputLen ≤ O) :
    (1 / (6 * (M : ℝ))) *
      ∑ o ∈ Finset.Icc 1 O, (predCount (fun i ↦ (req i).outputLen) o : ℝ) *
        ∑ o' ∈ Finset.Icc 1 o,
          (predCount (fun i ↦ (req i).outputLen) o' : ℝ) * (memVolume s o' : ℝ) +
    (1 / 6) *
      ∑ o ∈ Finset.Icc 1 O, (predCount (fun i ↦ (req i).outputLen) o : ℝ) * (o : ℝ) ≤
      (optLatency M req : ℝ) := by
  have hrob := optLatency_lower_bound_robust
    (predOut := fun i ↦ (req i).outputLen) (α := (1 : ℝ))
    harr hprompt hpos (fun i ↦ ⟨le_rfl, by simp⟩) le_rfl hM hpeak hO
  have h1 : (6 * (M : ℝ) * (1 : ℝ) ^ 2) = 6 * (M : ℝ) := by ring
  have h2 : (6 * (1 : ℝ)) = 6 := by ring
  rw [h1, h2] at hrob; exact hrob

end LatencyLowerBounds

end Papers.arxiv_2502_07115
