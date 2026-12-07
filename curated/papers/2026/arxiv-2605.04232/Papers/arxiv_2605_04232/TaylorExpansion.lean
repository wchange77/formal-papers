module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04232.ArithExpr
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness and First-Order Taylor Expansion of the Floating-Point Model

This module formalizes the recursive non-vanishing denominator condition, smoothness of the
floating-point evaluation model, directional derivatives, mixed second partial derivatives, and
first-order Taylor expansion with second-order Lagrange remainder of
Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"
(`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.ArithExpr.NonzeroDenomOn`,
  `Papers.arxiv_2605_04232.ArithExpr.IsDivFree.nonzeroDenomOn`,
  `Papers.arxiv_2605_04232.ArithExpr.IsConstDivFree.nonzeroDenomOn_iff`, and
  `Papers.arxiv_2605_04232.ArithExpr.nonzeroDenomOn_smul_Icc`: domain well-definedness of
  `ArithExpr.flModel` and segment preservation under uniform error bounds.
* `Papers.arxiv_2605_04232.ArithExpr.contDiffAt_flModel` and
  `Papers.arxiv_2605_04232.ArithExpr.hasDerivAt_flModel_line_zero`: $C^\infty$ smoothness of
  `flModel` in the rounding-error variables and exact directional derivative at zero error.
* `Papers.arxiv_2605_04232.errBasisVec`, `Papers.arxiv_2605_04232.errCoord`,
  `Papers.arxiv_2605_04232.sum_errCoord_smul_errBasisVec`, and
  `Papers.arxiv_2605_04232.ArithExpr.secondPartial`: combined relative/absolute error basis,
  coordinate decomposition, mixed second partial derivatives, symmetry, and directional-derivative
  characterization.
* `Papers.arxiv_2605_04232.ArithExpr.taylor_expansion_flModel_iteratedFDeriv`,
  `Papers.arxiv_2605_04232.ArithExpr.taylor_expansion_flModel`,
  `Papers.arxiv_2605_04232.ArithExpr.taylor_expansion_flModel_bounded`,
  `Papers.arxiv_2605_04232.ArithExpr.abs_flModel_sub_eval_le`, and
  `Papers.arxiv_2605_04232.ArithExpr.absRoundoffErr_le`: first-order Taylor expansion with
  second-order Lagrange remainder and triangle-inequality round-off decomposition.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 2.2: `ArithExpr.NonzeroDenomOn`,
  `ArithExpr.contDiffAt_flModel`, `ArithExpr.hasDerivAt_flModel_line_zero`,
  `ArithExpr.secondPartial`, `ArithExpr.taylor_expansion_flModel_iteratedFDeriv`,
  `ArithExpr.taylor_expansion_flModel`, `ArithExpr.taylor_expansion_flModel_bounded`,
  `ArithExpr.abs_flModel_sub_eval_le`, and `ArithExpr.absRoundoffErr_le`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2605_04232

/-! ### 1. Non-Vanishing Denominator Condition and Smoothness -/

namespace ArithExpr

/-- Recursive non-vanishing denominator condition for `e.flModel` at `(x, relErr, absErr)`. -/
def NonzeroDenomOn {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr absErr : Fin e.opCount → ℝ) : Prop :=
  match e with
  | var _ => True
  | const _ => True
  | add l r =>
      l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
      r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr)
  | sub l r =>
      l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
      r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr)
  | mul l r =>
      l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
      r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr)
  | div l r =>
      l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
      r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr) ∧
      r.flModel x (rightSlice relErr) (rightSlice absErr) ≠ 0

/-- Definitional expansion of `ArithExpr.NonzeroDenomOn`. -/
theorem nonzeroDenomOn_def {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (relErr absErr : Fin e.opCount → ℝ) :
    e.NonzeroDenomOn x relErr absErr = match e with
      | var _ => True
      | const _ => True
      | add l r =>
          l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
          r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr)
      | sub l r =>
          l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
          r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr)
      | mul l r =>
          l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
          r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr)
      | div l r =>
          l.NonzeroDenomOn x (leftSlice relErr) (leftSlice absErr) ∧
          r.NonzeroDenomOn x (rightSlice relErr) (rightSlice absErr) ∧
          r.flModel x (rightSlice relErr) (rightSlice absErr) ≠ 0 := by
  cases e <;> rfl

/-- Variable expressions trivially satisfy `NonzeroDenomOn`. -/
@[simp] theorem nonzeroDenomOn_var {m : ℕ} (j : Fin m) (x : Fin m → ℝ)
    (rel abs : Fin 0 → ℝ) : (var j).NonzeroDenomOn x rel abs := by trivial

/-- Constant expressions trivially satisfy `NonzeroDenomOn`. -/
@[simp] theorem nonzeroDenomOn_const {m : ℕ} (c : ℝ) (x : Fin m → ℝ)
    (rel abs : Fin 0 → ℝ) : (const c).NonzeroDenomOn x rel abs := by trivial

/-- `NonzeroDenomOn` for an addition expression `add l r`. -/
@[simp, grind =] theorem nonzeroDenomOn_add {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (l.opCount + r.opCount + 1) → ℝ) :
    (add l r).NonzeroDenomOn x rel abs ↔
      l.NonzeroDenomOn x (leftSlice rel) (leftSlice abs) ∧
      r.NonzeroDenomOn x (rightSlice rel) (rightSlice abs) := by rfl

/-- `NonzeroDenomOn` for a subtraction expression `sub l r`. -/
@[simp, grind =] theorem nonzeroDenomOn_sub {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (l.opCount + r.opCount + 1) → ℝ) :
    (sub l r).NonzeroDenomOn x rel abs ↔
      l.NonzeroDenomOn x (leftSlice rel) (leftSlice abs) ∧
      r.NonzeroDenomOn x (rightSlice rel) (rightSlice abs) := by rfl

/-- `NonzeroDenomOn` for a multiplication expression `mul l r`. -/
@[simp, grind =] theorem nonzeroDenomOn_mul {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (l.opCount + r.opCount + 1) → ℝ) :
    (mul l r).NonzeroDenomOn x rel abs ↔
      l.NonzeroDenomOn x (leftSlice rel) (leftSlice abs) ∧
      r.NonzeroDenomOn x (rightSlice rel) (rightSlice abs) := by rfl

/-- `NonzeroDenomOn` for a division expression `div l r`. -/
@[simp, grind =] theorem nonzeroDenomOn_div {m : ℕ} (l r : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin (l.opCount + r.opCount + 1) → ℝ) :
    (div l r).NonzeroDenomOn x rel abs ↔
      l.NonzeroDenomOn x (leftSlice rel) (leftSlice abs) ∧
      r.NonzeroDenomOn x (rightSlice rel) (rightSlice abs) ∧
      r.flModel x (rightSlice rel) (rightSlice abs) ≠ 0 := by rfl

/-- Every division-free expression satisfies `NonzeroDenomOn` unconditionally. -/
theorem IsDivFree.nonzeroDenomOn {m : ℕ} {e : ArithExpr m} (he : e.IsDivFree)
    (x : Fin m → ℝ) (rel abs : Fin e.opCount → ℝ) :
    e.NonzeroDenomOn x rel abs := by
  induction e with
  | var _ | const _ => trivial
  | add _ _ ihl ihr => exact ⟨ihl (isDivFree_add _ _ |>.mp he).1 _ _,
      ihr (isDivFree_add _ _ |>.mp he).2 _ _⟩
  | sub _ _ ihl ihr => exact ⟨ihl (isDivFree_sub _ _ |>.mp he).1 _ _,
      ihr (isDivFree_sub _ _ |>.mp he).2 _ _⟩
  | mul _ _ ihl ihr => exact ⟨ihl (isDivFree_mul _ _ |>.mp he).1 _ _,
      ihr (isDivFree_mul _ _ |>.mp he).2 _ _⟩
  | div _ _ => exact (isDivFree_div _ _ he).elim

/-- When every division in `e` has a constant denominator, `NonzeroDenomOn` is independent of the
rounding-error vectors `rel` and `abs`. -/
theorem IsConstDivFree.nonzeroDenomOn_iff {m : ℕ} {e : ArithExpr m} (he : e.IsConstDivFree)
    (x : Fin m → ℝ) (rel abs : Fin e.opCount → ℝ) :
    e.NonzeroDenomOn x rel abs ↔ e.NonzeroDenomOn x 0 0 := by
  induction e with
  | var _ | const _ => simp
  | add l r ihl ihr =>
      rw [isConstDivFree_add] at he
      simp [ihl he.1, ihr he.2]
  | sub l r ihl ihr =>
      rw [isConstDivFree_sub] at he
      simp [ihl he.1, ihr he.2]
  | mul l r ihl ihr =>
      rw [isConstDivFree_mul] at he
      simp [ihl he.1, ihr he.2]
  | div l r ihl _ =>
      rcases (isConstDivFree_div_iff l r).mp he with ⟨hl, c, rfl⟩
      simp [ihl hl]

/-- Uniform error bounds imply `NonzeroDenomOn` along the segment `[0, 1]` whenever all error
assignments within `[-ε, ε] × [-δ, δ]` keep denominators nonzero. -/
theorem nonzeroDenomOn_smul_Icc {m : ℕ} {e : ArithExpr m} {x : Fin m → ℝ}
    {rel abs : Fin e.opCount → ℝ} {ε δ : ℝ}
    (hrel : ∀ i, |rel i| ≤ ε) (habs : ∀ i, |abs i| ≤ δ)
    (hdom : ∀ rel' abs' : Fin e.opCount → ℝ,
      (∀ i, |rel' i| ≤ ε) → (∀ i, |abs' i| ≤ δ) → e.NonzeroDenomOn x rel' abs') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, e.NonzeroDenomOn x (t • rel) (t • abs) := by
  intro t ht
  refine hdom (t • rel) (t • abs) (fun i ↦ ?_) (fun i ↦ ?_)
  · simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1] using
      (mul_le_of_le_one_left (abs_nonneg (rel i)) ht.2).trans (hrel i)
  · simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1] using
      (mul_le_of_le_one_left (abs_nonneg (abs i)) ht.2).trans (habs i)

private theorem contDiff_leftSlicePair {k₁ k₂ : ℕ} :
    ContDiff ℝ ∞
      (fun y : (Fin (k₁ + k₂ + 1) → ℝ) × (Fin (k₁ + k₂ + 1) → ℝ) ↦
        (leftSlice y.1, leftSlice y.2)) := by
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.mpr fun i ↦ ?_
    simpa only [Function.comp_def, leftSlice_apply] using
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i.castAdd k₂).castSucc).comp contDiff_fst
  · refine contDiff_pi.mpr fun i ↦ ?_
    simpa only [Function.comp_def, leftSlice_apply] using
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i.castAdd k₂).castSucc).comp contDiff_snd

private theorem contDiff_rightSlicePair {k₁ k₂ : ℕ} :
    ContDiff ℝ ∞
      (fun y : (Fin (k₁ + k₂ + 1) → ℝ) × (Fin (k₁ + k₂ + 1) → ℝ) ↦
        (rightSlice y.1, rightSlice y.2)) := by
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.mpr fun i ↦ ?_
    simpa only [Function.comp_def, rightSlice_apply] using
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i.natAdd k₁).castSucc).comp contDiff_fst
  · refine contDiff_pi.mpr fun i ↦ ?_
    simpa only [Function.comp_def, rightSlice_apply] using
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i.natAdd k₁).castSucc).comp contDiff_snd

private theorem contDiff_lastErr_fst {k₁ k₂ : ℕ} :
    ContDiff ℝ ∞
      (fun y : (Fin (k₁ + k₂ + 1) → ℝ) × (Fin (k₁ + k₂ + 1) → ℝ) ↦ lastErr y.1) := by
  simpa only [Function.comp_def, lastErr_def] using
    (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last (k₁ + k₂))).comp contDiff_fst

private theorem contDiff_lastErr_snd {k₁ k₂ : ℕ} :
    ContDiff ℝ ∞
      (fun y : (Fin (k₁ + k₂ + 1) → ℝ) × (Fin (k₁ + k₂ + 1) → ℝ) ↦ lastErr y.2) := by
  simpa only [Function.comp_def, lastErr_def] using
    (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last (k₁ + k₂))).comp contDiff_snd

/-- Whenever `e.NonzeroDenomOn x rel abs` holds, `y ↦ e.flModel x y.1 y.2` is $C^\infty$ smooth
at `(rel, abs)`. -/
theorem contDiffAt_flModel {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ) (h : e.NonzeroDenomOn x rel abs) :
    ContDiffAt ℝ ∞
      (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦ e.flModel x y.1 y.2)
      (rel, abs) := by
  induction e with
  | var _ =>
      simp only [flModel_var]
      exact contDiffAt_const
  | const _ =>
      simp only [flModel_const]
      exact contDiffAt_const
  | add l r ihl ihr =>
      simp only [flModel_add]
      have hL : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            l.flModel x (leftSlice y.1) (leftSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihl (leftSlice rel) (leftSlice abs) h.1).comp (rel, abs)
            contDiff_leftSlicePair.contDiffAt
      have hR : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            r.flModel x (rightSlice y.1) (rightSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihr (rightSlice rel) (rightSlice abs) h.2).comp (rel, abs)
            contDiff_rightSlicePair.contDiffAt
      exact (((hL.add hR).mul (contDiffAt_const.add contDiff_lastErr_fst.contDiffAt)).add
        contDiff_lastErr_snd.contDiffAt)
  | sub l r ihl ihr =>
      simp only [flModel_sub]
      have hL : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            l.flModel x (leftSlice y.1) (leftSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihl (leftSlice rel) (leftSlice abs) h.1).comp (rel, abs)
            contDiff_leftSlicePair.contDiffAt
      have hR : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            r.flModel x (rightSlice y.1) (rightSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihr (rightSlice rel) (rightSlice abs) h.2).comp (rel, abs)
            contDiff_rightSlicePair.contDiffAt
      exact (((hL.sub hR).mul (contDiffAt_const.add contDiff_lastErr_fst.contDiffAt)).add
        contDiff_lastErr_snd.contDiffAt)
  | mul l r ihl ihr =>
      simp only [flModel_mul]
      have hL : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            l.flModel x (leftSlice y.1) (leftSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihl (leftSlice rel) (leftSlice abs) h.1).comp (rel, abs)
            contDiff_leftSlicePair.contDiffAt
      have hR : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            r.flModel x (rightSlice y.1) (rightSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihr (rightSlice rel) (rightSlice abs) h.2).comp (rel, abs)
            contDiff_rightSlicePair.contDiffAt
      exact (((hL.mul hR).mul (contDiffAt_const.add contDiff_lastErr_fst.contDiffAt)).add
        contDiff_lastErr_snd.contDiffAt)
  | div l r ihl ihr =>
      simp only [flModel_div]
      have hL : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            l.flModel x (leftSlice y.1) (leftSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihl (leftSlice rel) (leftSlice abs) h.1).comp (rel, abs)
            contDiff_leftSlicePair.contDiffAt
      have hR : ContDiffAt ℝ ∞
          (fun y : (Fin (l.opCount + r.opCount + 1) → ℝ) ×
              (Fin (l.opCount + r.opCount + 1) → ℝ) ↦
            r.flModel x (rightSlice y.1) (rightSlice y.2)) (rel, abs) := by
        simpa only [Function.comp_def] using
          (ihr (rightSlice rel) (rightSlice abs) h.2.1).comp (rel, abs)
            contDiff_rightSlicePair.contDiffAt
      exact (((hL.div hR h.2.2).mul
        (contDiffAt_const.add contDiff_lastErr_fst.contDiffAt)).add
        contDiff_lastErr_snd.contDiffAt)

/-! ### 2. First-Order Directional Derivative at Zero Error -/

/-- First-order directional derivative of `t ↦ e.flModel x (t • rel) (t • abs)` at `t = 0`. -/
theorem hasDerivAt_flModel_line_zero {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ) (h : e.NonzeroDenomOn x 0 0) :
    HasDerivAt (fun t : ℝ ↦ e.flModel x (t • rel) (t • abs))
      (∑ i : Fin e.opCount, e.partialE x i * rel i +
        ∑ i : Fin e.opCount, e.partialD x i * abs i) 0 := by
  induction e with
  | var j =>
      simpa [flModel_var] using hasDerivAt_const (0 : ℝ) (x j)
  | const c =>
      simpa [flModel_const] using hasDerivAt_const (0 : ℝ) c
  | add l r ihl ihr =>
      have hL := ihl (leftSlice rel) (leftSlice abs) (by simpa using h.1)
      have hR := ihr (rightSlice rel) (rightSlice abs) (by simpa using h.2)
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * lastErr rel) (lastErr rel) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lastErr rel)).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ t * lastErr abs) (lastErr abs) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (lastErr abs)
      have hcomb := ((hL.add hR).mul h1).add h2
      simp only [Pi.add_apply, zero_smul, flModel_zero, zero_mul, add_zero, mul_one] at hcomb
      simp only [flModel_add, leftSlice_smul, rightSlice_smul, lastErr_smul]
      refine hcomb.congr_deriv ?_
      rw [partialE_add, partialD_add, sum_opSplit_mul, sum_opSplit_mul]
      ring
  | sub l r ihl ihr =>
      have hL := ihl (leftSlice rel) (leftSlice abs) (by simpa using h.1)
      have hR := ihr (rightSlice rel) (rightSlice abs) (by simpa using h.2)
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * lastErr rel) (lastErr rel) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lastErr rel)).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ t * lastErr abs) (lastErr abs) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (lastErr abs)
      have hcomb := ((hL.sub hR).mul h1).add h2
      simp only [Pi.sub_apply, zero_smul, flModel_zero, zero_mul, add_zero, mul_one] at hcomb
      simp only [flModel_sub, leftSlice_smul, rightSlice_smul, lastErr_smul]
      refine hcomb.congr_deriv ?_
      rw [partialE_sub, partialD_sub, sum_opSplit_mul, sum_opSplit_mul]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
  | mul l r ihl ihr =>
      have hL := ihl (leftSlice rel) (leftSlice abs) (by simpa using h.1)
      have hR := ihr (rightSlice rel) (rightSlice abs) (by simpa using h.2)
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * lastErr rel) (lastErr rel) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lastErr rel)).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ t * lastErr abs) (lastErr abs) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (lastErr abs)
      have hcomb := ((hL.mul hR).mul h1).add h2
      simp only [Pi.mul_apply, zero_smul, flModel_zero, zero_mul, add_zero, mul_one] at hcomb
      simp only [flModel_mul, leftSlice_smul, rightSlice_smul, lastErr_smul]
      refine hcomb.congr_deriv ?_
      rw [partialE_mul, partialD_mul, sum_opSplit_mul, sum_opSplit_mul]
      have hL_rel : (∑ j : Fin l.opCount, l.partialE x j * r.eval x * leftSlice rel j) =
          (∑ j : Fin l.opCount, l.partialE x j * leftSlice rel j) * r.eval x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hR_rel : (∑ j : Fin r.opCount, l.eval x * r.partialE x j * rightSlice rel j) =
          l.eval x * (∑ j : Fin r.opCount, r.partialE x j * rightSlice rel j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hL_abs : (∑ j : Fin l.opCount, l.partialD x j * r.eval x * leftSlice abs j) =
          (∑ j : Fin l.opCount, l.partialD x j * leftSlice abs j) * r.eval x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hR_abs : (∑ j : Fin r.opCount, l.eval x * r.partialD x j * rightSlice abs j) =
          l.eval x * (∑ j : Fin r.opCount, r.partialD x j * rightSlice abs j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hL_rel, hR_rel, hL_abs, hR_abs]
      ring
  | div l r ihl ihr =>
      have hL := ihl (leftSlice rel) (leftSlice abs) (by simpa using h.1)
      have hR := ihr (rightSlice rel) (rightSlice abs) (by simpa using h.2.1)
      have hr0 : r.flModel x ((0 : ℝ) • rightSlice rel) ((0 : ℝ) • rightSlice abs) ≠ 0 := by
        simpa using h.2.2
      have hreval : r.eval x ≠ 0 := by
        simpa [zero_smul, flModel_zero] using hr0
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * lastErr rel) (lastErr rel) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lastErr rel)).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ t * lastErr abs) (lastErr abs) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (lastErr abs)
      have hcomb := ((hL.div hR hr0).mul h1).add h2
      simp only [Pi.div_apply, zero_smul, flModel_zero, zero_mul, add_zero, mul_one] at hcomb
      simp only [flModel_div, leftSlice_smul, rightSlice_smul, lastErr_smul]
      refine hcomb.congr_deriv ?_
      rw [partialE_div, partialD_div, sum_opSplit_mul, sum_opSplit_mul]
      have hL_rel : (∑ j : Fin l.opCount, l.partialE x j / r.eval x * leftSlice rel j) =
          (∑ j : Fin l.opCount, l.partialE x j * leftSlice rel j) / r.eval x := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hR_rel : (∑ j : Fin r.opCount,
            -(l.eval x * r.partialE x j) / (r.eval x * r.eval x) * rightSlice rel j) =
          -(l.eval x * ∑ j : Fin r.opCount, r.partialE x j * rightSlice rel j) /
            (r.eval x * r.eval x) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hL_abs : (∑ j : Fin l.opCount, l.partialD x j / r.eval x * leftSlice abs j) =
          (∑ j : Fin l.opCount, l.partialD x j * leftSlice abs j) / r.eval x := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hR_abs : (∑ j : Fin r.opCount,
            -(l.eval x * r.partialD x j) / (r.eval x * r.eval x) * rightSlice abs j) =
          -(l.eval x * ∑ j : Fin r.opCount, r.partialD x j * rightSlice abs j) /
            (r.eval x * r.eval x) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hL_rel, hR_rel, hL_abs, hR_abs]
      field_simp [hreval]
      ring

end ArithExpr

/-! ### 3. Combined Error Coordinates and Bilinear Expansion -/

/-- Standard basis vector in `(Fin k → ℝ) × (Fin k → ℝ)` corresponding to combined error index
`p : Fin (2 * k)` (`p < k` selects `e_p`, `p ≥ k` selects `d_{p - k}`). -/
def errBasisVec {k : ℕ} (p : Fin (2 * k)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  if h : p.1 < k then (Pi.single ⟨p.1, h⟩ 1, 0)
  else (0, Pi.single ⟨p.1 - k, by omega⟩ 1)

/-- Combined error coordinate `y_p` for `p : Fin (2 * k)`, equal to `rel_p` for `p < k` and
`abs_{p - k}` for `p ≥ k`. -/
def errCoord {k : ℕ} (rel abs : Fin k → ℝ) (p : Fin (2 * k)) : ℝ :=
  if h : p.1 < k then rel ⟨p.1, h⟩ else abs ⟨p.1 - k, by omega⟩

/-- Definitional expansion of `errBasisVec`. -/
theorem errBasisVec_def {k : ℕ} (p : Fin (2 * k)) :
    errBasisVec p =
      if h : p.1 < k then (Pi.single ⟨p.1, h⟩ 1, 0)
      else (0, Pi.single ⟨p.1 - k, by omega⟩ 1) := by rfl

/-- Definitional expansion of `errCoord`. -/
theorem errCoord_def {k : ℕ} (rel abs : Fin k → ℝ) (p : Fin (2 * k)) :
    errCoord rel abs p = if h : p.1 < k then rel ⟨p.1, h⟩ else abs ⟨p.1 - k, by omega⟩ := by rfl

/-- `errCoord` vanishes at zero relative and absolute error vectors. -/
@[simp, grind =] theorem errCoord_zero {k : ℕ} (p : Fin (2 * k)) :
    errCoord (0 : Fin k → ℝ) 0 p = 0 := by
  dsimp [errCoord]
  split_ifs <;> rfl

/-- `errCoord` commutes with scalar multiplication. -/
@[simp, grind =] theorem errCoord_smul {k : ℕ} (t : ℝ) (rel abs : Fin k → ℝ) (p : Fin (2 * k)) :
    errCoord (t • rel) (t • abs) p = t * errCoord rel abs p := by
  dsimp [errCoord]
  split_ifs <;> rfl

/-- Decomposition of `(rel, abs) : (Fin k → ℝ) × (Fin k → ℝ)` in the combined basis
`errBasisVec`. -/
theorem sum_errCoord_smul_errBasisVec {k : ℕ} (rel abs : Fin k → ℝ) :
    ∑ p : Fin (2 * k), errCoord rel abs p • errBasisVec p = (rel, abs) := by
  have hsum : ∑ p : Fin (2 * k), errCoord rel abs p • errBasisVec p =
      ∑ p : Fin (k + k),
        errCoord rel abs (p.cast (two_mul k).symm) • errBasisVec (p.cast (two_mul k).symm) :=
    Fintype.sum_equiv (finCongr (two_mul k)) _ _ (fun _ ↦ by rfl)
  rw [hsum, Fin.sum_univ_add]
  have hL : ∀ i : Fin k,
      errCoord rel abs ((i.castAdd k).cast (two_mul k).symm) •
          errBasisVec ((i.castAdd k).cast (two_mul k).symm) =
        (rel i • Pi.single i (1 : ℝ), (0 : Fin k → ℝ)) := by
    intro i
    simp [errCoord, errBasisVec, i.isLt, Prod.smul_mk]
  have hR : ∀ i : Fin k,
      errCoord rel abs ((i.natAdd k).cast (two_mul k).symm) •
          errBasisVec ((i.natAdd k).cast (two_mul k).symm) =
        ((0 : Fin k → ℝ), abs i • Pi.single i (1 : ℝ)) := by
    intro i
    simp [errCoord, errBasisVec, Prod.smul_mk]
  simp_rw [hL, hR]
  ext j
  · simp [Prod.fst_sum, Pi.single_apply]
  · simp [Prod.snd_sum, Pi.single_apply]

private theorem bilin_apply_self_eq_sum {k : ℕ}
    (B : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
    (rel abs : Fin k → ℝ) :
    B (rel, abs) (rel, abs) =
      ∑ p : Fin (2 * k), ∑ q : Fin (2 * k),
        B (errBasisVec p) (errBasisVec q) * errCoord rel abs p * errCoord rel abs q := by
  have h1 : B (rel, abs) (rel, abs) =
      ∑ p : Fin (2 * k), errCoord rel abs p * B (errBasisVec p) (rel, abs) := by
    conv => enter [1, 1]; rw [← sum_errCoord_smul_errBasisVec rel abs]
    simp [map_sum, map_smul]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h2 : B (errBasisVec p) (rel, abs) =
      ∑ q : Fin (2 * k), errCoord rel abs q * B (errBasisVec p) (errBasisVec q) := by
    conv_lhs => rw [← sum_errCoord_smul_errBasisVec rel abs]
    simp [map_sum, map_smul]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-! ### 4. Second Partial Derivatives and First-Order Taylor Expansion -/

namespace ArithExpr

/-- Second mixed partial derivative `∂²f̃/(∂y_p ∂y_q)(x, rel', abs')` of `e.flModel x` with
respect to combined error coordinates `y : Fin (2 * e.opCount)`. -/
def secondPartial {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel' abs' : Fin e.opCount → ℝ) (p q : Fin (2 * e.opCount)) : ℝ :=
  fderiv ℝ
    (fderiv ℝ (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦ e.flModel x y.1 y.2))
    (rel', abs') (errBasisVec p) (errBasisVec q)

/-- Definitional expansion of `ArithExpr.secondPartial`. -/
theorem secondPartial_def {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel' abs' : Fin e.opCount → ℝ) (p q : Fin (2 * e.opCount)) :
    e.secondPartial x rel' abs' p q =
      fderiv ℝ
        (fderiv ℝ (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦ e.flModel x y.1 y.2))
        (rel', abs') (errBasisVec p) (errBasisVec q) := by rfl

/-- Identification of `secondPartial` with the second Fréchet derivative `iteratedFDeriv ℝ 2`. -/
theorem secondPartial_eq_iteratedFDeriv {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel' abs' : Fin e.opCount → ℝ) (p q : Fin (2 * e.opCount)) :
    e.secondPartial x rel' abs' p q =
      iteratedFDeriv ℝ 2
        (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦ e.flModel x y.1 y.2)
        (rel', abs') ![errBasisVec p, errBasisVec q] := by
  rw [secondPartial_def, iteratedFDeriv_two_apply]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Symmetry of mixed second partial derivatives `secondPartial` under `NonzeroDenomOn`. -/
theorem secondPartial_comm {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    {rel' abs' : Fin e.opCount → ℝ} (h : e.NonzeroDenomOn x rel' abs')
    (p q : Fin (2 * e.opCount)) :
    e.secondPartial x rel' abs' p q = e.secondPartial x rel' abs' q p := by
  have hcd : ContDiffAt ℝ 2
      (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦ e.flModel x y.1 y.2)
      (rel', abs') :=
    (contDiffAt_flModel e x rel' abs' h).of_le (by norm_cast)
  exact hcd.isSymmSndFDerivAt (by simp) (errBasisVec p) (errBasisVec q)

/-- Identification of `secondPartial` with the iterated 1D directional coordinate derivative. -/
theorem secondPartial_eq_deriv_deriv {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    {rel' abs' : Fin e.opCount → ℝ} (h : e.NonzeroDenomOn x rel' abs')
    (p q : Fin (2 * e.opCount)) :
    e.secondPartial x rel' abs' p q =
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        e.flModel x
          (rel' + t • (errBasisVec p).1 + s • (errBasisVec q).1)
          (abs' + t • (errBasisVec p).2 + s • (errBasisVec q).2)) 0) 0 := by
  let F : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) → ℝ := fun y ↦ e.flModel x y.1 y.2
  let z : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) := (rel', abs')
  let u := errBasisVec p
  let w := errBasisVec q
  have hcd2 : ContDiffAt ℝ 2 F z := (contDiffAt_flModel e x rel' abs' h).of_le (by norm_cast)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (z + t • u) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ z + t • u) 0 :=
      (by fun_prop : Continuous _).continuousAt
    have hdiff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ F y :=
      (hcd2.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
    exact (by simpa [z] using hcont.tendsto :
      Tendsto (fun t : ℝ ↦ z + t • u) (𝓝 0) (𝓝 z)).eventually hdiff
  have hinner : (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      e.flModel x (rel' + t • u.1 + s • w.1) (abs' + t • u.2 + s • w.2)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ F (z + t • u) w := by
    refine hev.mono fun t ht ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ z + t • u + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (z + t • u)
    have ht' : HasFDerivAt F (fderiv ℝ F (z + t • u)) (z + t • u + (0 : ℝ) • w) := by
      simpa using ht.hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ ↦ F (z + t • u + s • w)) (fderiv ℝ F (z + t • u) w) 0 := by
      simpa [Function.comp_def] using (ht'.comp_hasDerivAt 0 hline)
    simpa [F, z, u, w, add_assoc] using hd.deriv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have houter : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (z + t • u) w)
      (fderiv ℝ (fderiv ℝ F) z u w) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    have hf2' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) (z + (0 : ℝ) • u) := by
      simpa using hf2.hasFDerivAt
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
        (hf2'.comp_hasDerivAt 0 hline)
  rw [secondPartial_def]
  exact ((houter.congr_of_eventuallyEq hinner).deriv).symm

private theorem deriv_deriv_line_eq_fderiv_two {k : ℕ}
    {F : ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ} {v : (Fin k → ℝ) × (Fin k → ℝ)} {θ : ℝ}
    (hF : ContDiffAt ℝ 2 F (θ • v)) :
    deriv (deriv (fun s : ℝ ↦ F (s • v))) θ = fderiv ℝ (fderiv ℝ F) (θ • v) v v := by
  have hev_diff : ∀ᶠ s in 𝓝 θ, DifferentiableAt ℝ F (s • v) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s • v) θ := (by fun_prop : Continuous _).continuousAt
    have hdiff : ∀ᶠ y in 𝓝 (θ • v), DifferentiableAt ℝ F y :=
      (hF.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
    exact hcont.tendsto.eventually hdiff
  have hev_deriv : deriv (fun s : ℝ ↦ F (s • v)) =ᶠ[𝓝 θ] fun s : ℝ ↦ fderiv ℝ F (s • v) v := by
    refine hev_diff.mono fun s hs ↦ ?_
    have hline : HasDerivAt (fun t : ℝ ↦ t • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v
    exact (hs.hasFDerivAt.comp_hasDerivAt s hline).deriv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ F) (θ • v) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have houter : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (s • v) v)
      (fderiv ℝ (fderiv ℝ F) (θ • v) v v) θ := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • v) v θ := by
      simpa using (hasDerivAt_id θ).smul_const v
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt θ
        (hf2.hasFDerivAt.comp_hasDerivAt θ hline)
  rw [hev_deriv.deriv_eq, houter.deriv]

private theorem exists_theta_taylor_line_aux {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, e.NonzeroDenomOn x (t • rel) (t • abs)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      e.taylorRem₂ x rel abs =
        (1 / 2 : ℝ) *
          fderiv ℝ
            (fderiv ℝ (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦
              e.flModel x y.1 y.2))
            (θ • (rel, abs)) (rel, abs) (rel, abs) +
        ∑ i : Fin e.opCount, e.partialD x i * abs i := by
  let F : ((Fin e.opCount → ℝ) × (Fin e.opCount → ℝ)) → ℝ := fun y ↦ e.flModel x y.1 y.2
  let v : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) := (rel, abs)
  let φ : ℝ → ℝ := fun t ↦ F (t • v)
  have hF_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (t • v) := fun t ht ↦
    contDiffAt_flModel e x (t • rel) (t • abs) (h t ht)
  have hφ_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ t := fun t ht ↦ by
    simpa only [Function.comp_def, φ] using
      ((hF_Icc t ht).of_le (by norm_cast)).comp t
        (by fun_prop : ContDiff ℝ 2 fun s : ℝ ↦ s • v).contDiffAt
  have hφ_on : ContDiffOn ℝ 2 φ (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ (hφ_Icc t ht).contDiffWithinAt
  obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x₀ := (0 : ℝ)) (x := (1 : ℝ))
      (n := 1) zero_ne_one (by norm_num; simpa using hφ_on)
  rw [uIoo_of_le zero_le_one] at hθ_mem
  have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ_mem
  have hpoly : taylorWithinEval φ 1 (uIcc (0 : ℝ) 1) 0 1 = φ 0 + deriv φ 0 := by
    have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
    have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
    have h0_cd : ContDiffAt ℝ 1 φ 0 :=
      (hφ_Icc 0 (left_mem_Icc.mpr zero_le_one)).of_le (by norm_cast)
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one, sub_zero]
    rw [iteratedDerivWithin_eq_iteratedDeriv hu h0_cd h0_mem, iteratedDeriv_one]
  have hφ0 : φ 0 = e.eval x := by
    simp [φ, F, v]
  have hφ1 : φ 1 = e.flModel x rel abs := by
    simp [φ, F, v]
  have hd0 : deriv φ 0 =
      ∑ i : Fin e.opCount, e.partialE x i * rel i +
      ∑ i : Fin e.opCount, e.partialD x i * abs i := by
    have h0_nz : e.NonzeroDenomOn x 0 0 := by
      simpa using h 0 (left_mem_Icc.mpr zero_le_one)
    exact (hasDerivAt_flModel_line_zero e x rel abs h0_nz).deriv
  have h2 : iteratedDeriv 2 φ θ = fderiv ℝ (fderiv ℝ F) (θ • v) v v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_deriv_line_eq_fderiv_two ((hF_Icc θ hθ_Icc).of_le (by norm_cast))
  refine ⟨θ, hθ_mem, ?_⟩
  rw [hpoly, hφ0, hφ1, hd0, h2] at hθ_eq
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sub_zero, one_pow, mul_one]
    at hθ_eq
  rw [taylorRem₂_def]
  linarith

/-- First-order Taylor expansion with second-order `iteratedFDeriv ℝ 2` Lagrange remainder. -/
theorem taylor_expansion_flModel_iteratedFDeriv {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, e.NonzeroDenomOn x (t • rel) (t • abs)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      e.taylorRem₂ x rel abs =
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2
          (fun y : (Fin e.opCount → ℝ) × (Fin e.opCount → ℝ) ↦ e.flModel x y.1 y.2)
          (θ • rel, θ • abs) (fun _ ↦ (rel, abs)) +
        ∑ i : Fin e.opCount, e.partialD x i * abs i := by
  obtain ⟨θ, hθ, hrem⟩ := exists_theta_taylor_line_aux e x rel abs h
  refine ⟨θ, hθ, ?_⟩
  rw [hrem, iteratedFDeriv_two_apply]
  rfl

/-- First-order Taylor expansion with second-order Lagrange remainder expressed via coordinate
second partial derivatives `secondPartial`. -/
theorem taylor_expansion_flModel {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, e.NonzeroDenomOn x (t • rel) (t • abs)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      e.taylorRem₂ x rel abs =
        (1 / 2 : ℝ) * ∑ p : Fin (2 * e.opCount), ∑ q : Fin (2 * e.opCount),
          e.secondPartial x (θ • rel) (θ • abs) p q *
            errCoord rel abs p * errCoord rel abs q +
        ∑ i : Fin e.opCount, e.partialD x i * abs i := by
  obtain ⟨θ, hθ, hrem⟩ := exists_theta_taylor_line_aux e x rel abs h
  refine ⟨θ, hθ, ?_⟩
  rw [hrem]
  congr 2
  exact bilin_apply_self_eq_sum _ rel abs

/-- Bounded-remainder form of the first-order Taylor expansion: if `|rel i| ≤ ε` and
`|abs i| ≤ δ`, the second-order Lagrange evaluation point `(e', d')` satisfies `|e' i| ≤ ε`
and `|d' i| ≤ δ`. -/
theorem taylor_expansion_flModel_bounded {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ) {ε δ : ℝ}
    (hrel : ∀ i, |rel i| ≤ ε) (habs : ∀ i, |abs i| ≤ δ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, e.NonzeroDenomOn x (t • rel) (t • abs)) :
    ∃ e' d' : Fin e.opCount → ℝ,
      (∀ i, |e' i| ≤ ε) ∧ (∀ i, |d' i| ≤ δ) ∧
      e.taylorRem₂ x rel abs =
        (1 / 2 : ℝ) * ∑ p : Fin (2 * e.opCount), ∑ q : Fin (2 * e.opCount),
          e.secondPartial x e' d' p q * errCoord rel abs p * errCoord rel abs q +
        ∑ i : Fin e.opCount, e.partialD x i * abs i := by
  obtain ⟨θ, hθ, hrem⟩ := taylor_expansion_flModel e x rel abs h
  refine ⟨θ • rel, θ • abs, fun i ↦ ?_, fun i ↦ ?_, hrem⟩
  · simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hθ.1] using
      (mul_le_of_le_one_left (abs_nonneg (rel i)) hθ.2.le).trans (hrel i)
  · simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hθ.1] using
      (mul_le_of_le_one_left (abs_nonneg (abs i)) hθ.2.le).trans (habs i)

/-- Triangle-inequality separation of the round-off error into the first-order term and the
magnitude of the second-order remainder. -/
theorem abs_flModel_sub_eval_le {m : ℕ} (e : ArithExpr m) (x : Fin m → ℝ)
    (rel abs : Fin e.opCount → ℝ) :
    |e.flModel x rel abs - e.eval x| ≤ e.firstOrderTerm x rel + |e.taylorRem₂ x rel abs| := by
  have hsplit : e.flModel x rel abs - e.eval x =
      (∑ i : Fin e.opCount, e.partialE x i * rel i) + e.taylorRem₂ x rel abs := by
    rw [taylorRem₂_def]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  gcongr
  simpa [firstOrderTerm_def] using Finset.abs_sum_le_sum_abs (fun i ↦ e.partialE x i * rel i) _

/-- Triangle-inequality bound for state-dependent `absRoundoffErr`. -/
theorem absRoundoffErr_le {m : ℕ} (e : ArithExpr m)
    (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ) (x : Fin m → ℝ) :
    e.absRoundoffErr relErr absErr x ≤
      e.firstOrderTerm x (relErr x) + |e.taylorRem₂ x (relErr x) (absErr x)| := by
  rw [absRoundoffErr_apply]
  exact abs_flModel_sub_eval_le e x (relErr x) (absErr x)

end ArithExpr

end Papers.arxiv_2605_04232
