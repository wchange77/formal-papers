module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Guaranteed Fast Implementation of
   the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
   Convexity of w-Optimization", arXiv:2606.09505 (v1), https://arxiv.org/abs/2606.09505v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Matrix Calculus Preliminaries and Higher-Order Log-Determinant Derivatives

This module formalizes the differential-calculus and matrix-algebra preliminaries for the
split covariance intersection $w$-optimization problem from `arXiv:2606.09505v1` (Section 3
and Subsection 3.1):

## Main declarations

- **Log-determinant first derivative**: `Papers.arxiv_2606_09505.hasDerivAt_log_det` and
  `Papers.arxiv_2606_09505.deriv_log_det`.
- **Matrix inverse differentiation and smoothness**:
  `Papers.arxiv_2606_09505.hasDerivAt_matrix_inv`,
  `Papers.arxiv_2606_09505.deriv_matrix_inv`, and
  `Papers.arxiv_2606_09505.contDiffAt_matrix_inv`.
- **Fused covariance matrix identities**:
  `Papers.arxiv_2606_09505.fusedMatrix_eq_mul_inv_mul`,
  `Papers.arxiv_2606_09505.fusedMatrix_eq_mul_inv_mul_comm`, and
  `Papers.arxiv_2606_09505.log_det_fusedMatrix_eq`.
- **Cyclic trace identities**:
  `Papers.arxiv_2606_09505.trace_mul_cyclic₂`,
  `Papers.arxiv_2606_09505.trace_mul_cyclic₃`, and
  `Papers.arxiv_2606_09505.trace_mul_cyclic₄`.
- **General higher-order derivatives of `w ↦ Real.log (M w).det`**:
  `Papers.arxiv_2606_09505.contDiffAt_log_det`,
  `Papers.arxiv_2606_09505.iteratedDeriv_one_log_det`,
  `Papers.arxiv_2606_09505.iteratedDeriv_two_log_det`,
  `Papers.arxiv_2606_09505.iteratedDeriv_three_log_det`, and
  `Papers.arxiv_2606_09505.iteratedDeriv_four_log_det`.
- **Derivatives of the fused covariance log-determinant objective**:
  `Papers.arxiv_2606_09505.iteratedDeriv_one_log_det_fused`,
  `Papers.arxiv_2606_09505.iteratedDeriv_two_log_det_fused`,
  `Papers.arxiv_2606_09505.iteratedDeriv_three_log_det_fused`, and
  `Papers.arxiv_2606_09505.iteratedDeriv_four_log_det_fused`.

## Source correspondence

- `LI_Hao_EFISCIF.tex`:
  - Section 3, `lm:diff1`: `hasDerivAt_log_det`, `deriv_log_det`.
  - Section 3, `lm:diff_inv`: `hasDerivAt_matrix_inv`, `deriv_matrix_inv`, `contDiffAt_matrix_inv`.
  - Section 3, `lm:lndetP`: `fusedMatrix_eq_mul_inv_mul`, `fusedMatrix_eq_mul_inv_mul_comm`,
    `log_det_fusedMatrix_eq`.
  - Section 3, `lm:trcyclic`: `trace_mul_cyclic₂`, `trace_mul_cyclic₃`, `trace_mul_cyclic₄`.
  - Subsection 3.1, `eq:lndetP_1stDif`–`eq:lndetP_4thDif`:
    `iteratedDeriv_one_log_det_fused`, `iteratedDeriv_two_log_det_fused`,
    `iteratedDeriv_three_log_det_fused`, `iteratedDeriv_four_log_det_fused`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ContDiff Matrix.Norms.Operator Topology

namespace Papers.arxiv_2606_09505

/-- Every real positive-definite matrix is a unit in the matrix ring. -/
lemma posDef_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr hA.det_pos.ne'.isUnit

/-! ### First-Order Derivative of `log det` and Matrix Inverse Calculus -/

section FirstOrderAndInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's log-determinant derivative formula for an invertible matrix curve: if
`HasDerivAt M M' w` and `(M w).det ≠ 0`, then `t ↦ Real.log (M t).det` has derivative
`((M w)⁻¹ * M').trace` at `w`. -/
theorem hasDerivAt_log_det_of_det_ne_zero {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {w : ℝ}
    (hM : HasDerivAt M M' w) (hdet : (M w).det ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (M t).det) (((M w)⁻¹ * M').trace) w :=
  ((Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet).comp_hasDerivAt w hM).congr_deriv rfl

/-- Jacobi's log-determinant derivative formula for a positive-definite matrix curve: if
`HasDerivAt M M' w` and `(M w).PosDef`, then `t ↦ Real.log (M t).det` has derivative
`((M w)⁻¹ * M').trace` at `w`. -/
theorem hasDerivAt_log_det {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {w : ℝ}
    (hM : HasDerivAt M M' w) (hpos : (M w).PosDef) :
    HasDerivAt (fun t ↦ Real.log (M t).det) (((M w)⁻¹ * M').trace) w :=
  hasDerivAt_log_det_of_det_ne_zero hM hpos.det_pos.ne'

/-- Explicit derivative of `t ↦ Real.log (M t).det` at a point `w` where `M` is differentiable
and `(M w).det ≠ 0`. -/
theorem deriv_log_det_of_det_ne_zero {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : DifferentiableAt ℝ M w) (hdet : (M w).det ≠ 0) :
    deriv (fun t ↦ Real.log (M t).det) w = ((M w)⁻¹ * deriv M w).trace :=
  (hasDerivAt_log_det_of_det_ne_zero hM.hasDerivAt hdet).deriv

/-- Explicit derivative of `t ↦ Real.log (M t).det` at a point `w` where `M` is differentiable
and `(M w).PosDef`. -/
theorem deriv_log_det {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : DifferentiableAt ℝ M w) (hpos : (M w).PosDef) :
    deriv (fun t ↦ Real.log (M t).det) w = ((M w)⁻¹ * deriv M w).trace :=
  (hasDerivAt_log_det hM.hasDerivAt hpos).deriv

/-- Derivative of the matrix inverse along a differentiable curve `M` at a point `w` where
`IsUnit (M w)`: `HasDerivAt (fun t ↦ (M t)⁻¹) (-(M w)⁻¹ * M' * (M w)⁻¹) w`. -/
theorem hasDerivAt_matrix_inv {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {w : ℝ}
    (hM : HasDerivAt M M' w) (hunit : IsUnit (M w)) :
    HasDerivAt (fun t ↦ (M t)⁻¹) (-(M w)⁻¹ * M' * (M w)⁻¹) w := by
  refine ((Matrix.hasFDerivAt_inv_of_isUnit hunit).comp_hasDerivAt w hM).congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, neg_mul]

/-- Explicit derivative of `t ↦ (M t)⁻¹` at a point `w` where `M` is differentiable and
`IsUnit (M w)`. -/
theorem deriv_matrix_inv {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : DifferentiableAt ℝ M w) (hunit : IsUnit (M w)) :
    deriv (fun t ↦ (M t)⁻¹) w = -(M w)⁻¹ * deriv M w * (M w)⁻¹ :=
  (hasDerivAt_matrix_inv hM.hasDerivAt hunit).deriv

/-- Smoothness (`ContDiffAt ℝ n`) of `t ↦ (M t)⁻¹` at a point `w` where `ContDiffAt ℝ n M w`
and `IsUnit (M w)`. -/
theorem contDiffAt_matrix_inv {n : ℕ∞ω} {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : ContDiffAt ℝ n M w) (hunit : IsUnit (M w)) :
    ContDiffAt ℝ n (fun t ↦ (M t)⁻¹) w :=
  (Matrix.contDiffAt_inv_of_isUnit (m := n) hunit).comp w hM

end FirstOrderAndInverse

/-! ### Fused Covariance Matrix Identities and Cyclic Trace Property -/

section FusedAlgebraAndTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parallel-sum identity `(P₁⁻¹ + P₂⁻¹)⁻¹ = P₂ * (P₁ + P₂)⁻¹ * P₁` for positive-definite real
matrices `P₁` and `P₂`. -/
theorem fusedMatrix_eq_mul_inv_mul_comm {P₁ P₂ : Matrix ι ι ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    (P₁⁻¹ + P₂⁻¹)⁻¹ = P₂ * (P₁ + P₂)⁻¹ * P₁ := by
  have hu₁ : IsUnit P₁.det := hP₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit P₂.det := hP₂.det_pos.ne'.isUnit
  have hu₁₂ : IsUnit (P₁ + P₂).det := (hP₁.add hP₂).det_pos.ne'.isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc (P₁⁻¹ + P₂⁻¹) * (P₂ * (P₁ + P₂)⁻¹ * P₁)
      = P₁⁻¹ * P₂ * (P₁ + P₂)⁻¹ * P₁ + (P₂⁻¹ * P₂) * (P₁ + P₂)⁻¹ * P₁ := by
        simp only [add_mul, mul_assoc]
    _ = P₁⁻¹ * P₂ * (P₁ + P₂)⁻¹ * P₁ + (P₁⁻¹ * P₁) * (P₁ + P₂)⁻¹ * P₁ := by
        rw [Matrix.nonsing_inv_mul P₂ hu₂, Matrix.nonsing_inv_mul P₁ hu₁]
    _ = (P₁⁻¹ * P₂ + P₁⁻¹ * P₁) * (P₁ + P₂)⁻¹ * P₁ := by
        rw [← add_mul, ← add_mul]
    _ = P₁⁻¹ * ((P₁ + P₂) * (P₁ + P₂)⁻¹) * P₁ := by
        rw [← mul_add, add_comm P₂ P₁, mul_assoc P₁⁻¹ (P₁ + P₂) (P₁ + P₂)⁻¹]
    _ = P₁⁻¹ * P₁ := by
        rw [Matrix.mul_nonsing_inv (P₁ + P₂) hu₁₂, mul_one]
    _ = 1 := Matrix.nonsing_inv_mul P₁ hu₁

/-- Parallel-sum identity `(P₁⁻¹ + P₂⁻¹)⁻¹ = P₁ * (P₁ + P₂)⁻¹ * P₂` for positive-definite real
matrices `P₁` and `P₂`. -/
theorem fusedMatrix_eq_mul_inv_mul {P₁ P₂ : Matrix ι ι ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    (P₁⁻¹ + P₂⁻¹)⁻¹ = P₁ * (P₁ + P₂)⁻¹ * P₂ := by
  rw [add_comm P₁⁻¹ P₂⁻¹, fusedMatrix_eq_mul_inv_mul_comm hP₂ hP₁, add_comm P₂ P₁]

/-- Log-determinant identity for the fused covariance matrix:
`\mathrm{ln}\det((P_1^{-1} + P_2^{-1})^{-1}) = \mathrm{ln}\det(P_1) + \mathrm{ln}\det(P_2)
- \mathrm{ln}\det(P_1 + P_2)` for positive-definite `P₁` and `P₂`. -/
theorem log_det_fusedMatrix_eq {P₁ P₂ : Matrix ι ι ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    Real.log ((P₁⁻¹ + P₂⁻¹)⁻¹).det =
      Real.log P₁.det + Real.log P₂.det - Real.log (P₁ + P₂).det := by
  have h₁ : P₁.det ≠ 0 := hP₁.det_pos.ne'
  have h₂ : P₂.det ≠ 0 := hP₂.det_pos.ne'
  have h₁₂ : (P₁ + P₂).det ≠ 0 := (hP₁.add hP₂).det_pos.ne'
  rw [fusedMatrix_eq_mul_inv_mul hP₁ hP₂, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Real.log_mul (mul_ne_zero h₁ (inv_ne_zero h₁₂)) h₂,
    Real.log_mul h₁ (inv_ne_zero h₁₂), Real.log_inv]
  ring

/-- Two-factor cyclic property of the matrix trace: `(M₁ * M₂).trace = (M₂ * M₁).trace`. -/
theorem trace_mul_cyclic₂ {m n α : Type*} [Fintype m] [Fintype n]
    [CommSemiring α] (M₁ : Matrix m n α) (M₂ : Matrix n m α) :
    (M₁ * M₂).trace = (M₂ * M₁).trace :=
  Matrix.trace_mul_comm M₁ M₂

/-- Three-factor cyclic property of the matrix trace:
`(M₁ * M₂ * M₃).trace = (M₂ * M₃ * M₁).trace`. -/
theorem trace_mul_cyclic₃ {m n p α : Type*} [Fintype m] [Fintype n] [Fintype p]
    [CommSemiring α] (M₁ : Matrix m n α) (M₂ : Matrix n p α) (M₃ : Matrix p m α) :
    (M₁ * M₂ * M₃).trace = (M₂ * M₃ * M₁).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm M₁ (M₂ * M₃)]

/-- Four-factor cyclic property of the matrix trace:
`(M₁ * M₂ * M₃ * M₄).trace = (M₂ * M₃ * M₄ * M₁).trace`. -/
theorem trace_mul_cyclic₄ {m n p q α : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [CommSemiring α] (M₁ : Matrix m n α) (M₂ : Matrix n p α)
    (M₃ : Matrix p q α) (M₄ : Matrix q m α) :
    (M₁ * M₂ * M₃ * M₄).trace = (M₂ * M₃ * M₄ * M₁).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm M₁ (M₂ * (M₃ * M₄)),
    ← Matrix.mul_assoc]

end FusedAlgebraAndTrace

/-! ### Higher-Order Derivatives of `w ↦ Real.log (M w).det` -/

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {ι : Type*} [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) {m : ℕ} (hm : m < 4)
    {w : ℝ} (hw : w ∈ s) :
    DifferentiableAt ℝ (iteratedDeriv m M) w := by
  have hcon : ContDiffOn ℝ 4 M s := fun t ht ↦ (hM t ht).contDiffWithinAt
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m M s) s :=
    hcon.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hs.uniqueDiffOn
  have hdiff' : DifferentiableOn ℝ (iteratedDeriv m M) s :=
    hdiff.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen hs ht).symm
  exact hdiff'.differentiableAt (hs.mem_nhds hw)

section GeneralHigherOrderLogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smoothness (`ContDiffAt ℝ n`) of `t ↦ Real.log (M t).det` at a point `w` where
`ContDiffAt ℝ n M w` and `(M w).PosDef`. -/
theorem contDiffAt_log_det {n : ℕ∞ω} {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : ContDiffAt ℝ n M w) (hpos : (M w).PosDef) :
    ContDiffAt ℝ n (fun t ↦ Real.log (M t).det) w := by
  have hdet : ContDiffAt ℝ n (fun t ↦ (M t).det) w :=
    Matrix.contDiff_det.contDiffAt.comp w hM
  exact (Real.contDiffAt_log.mpr hpos.det_pos.ne').comp w hdet

private lemma hasDerivAt_inv_mul_iteratedDeriv {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) (hpos : ∀ t ∈ s, (M t).PosDef)
    {k : ℕ} (hk : k < 4) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ (M u)⁻¹ * iteratedDeriv k M u)
      (-(((M t)⁻¹ * deriv M t) * ((M t)⁻¹ * iteratedDeriv k M t)) +
        (M t)⁻¹ * iteratedDeriv (k + 1) M t) t := by
  have hM0 : DifferentiableAt ℝ M t := by
    simpa only [iteratedDeriv_zero] using
      differentiableAt_iteratedDeriv_of_contDiffAt hs hM (by decide : 0 < 4) ht
  have hinv : HasDerivAt (fun u ↦ (M u)⁻¹) (-(M t)⁻¹ * deriv M t * (M t)⁻¹) t :=
    hasDerivAt_matrix_inv hM0.hasDerivAt (posDef_isUnit (hpos t ht))
  have hMk : HasDerivAt (iteratedDeriv k M) (iteratedDeriv (k + 1) M t) t := by
    rw [iteratedDeriv_succ]
    exact (differentiableAt_iteratedDeriv_of_contDiffAt hs hM hk ht).hasDerivAt
  have hmul : HasDerivAt (fun u ↦ (M u)⁻¹ * iteratedDeriv k M u)
      ((-(M t)⁻¹ * deriv M t * (M t)⁻¹) * iteratedDeriv k M t +
        (M t)⁻¹ * iteratedDeriv (k + 1) M t) t :=
    hinv.fun_mul hMk
  refine hmul.congr_deriv ?_
  simp only [neg_mul, mul_assoc]

private lemma hasDerivAt_inv_mul_deriv {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) (hpos : ∀ t ∈ s, (M t).PosDef)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ (M u)⁻¹ * deriv M u)
      (-(((M t)⁻¹ * deriv M t) * ((M t)⁻¹ * deriv M t)) +
        (M t)⁻¹ * iteratedDeriv 2 M t) t := by
  have h := hasDerivAt_inv_mul_iteratedDeriv hs hM hpos (by decide : 1 < 4) ht
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h
  simp only [iteratedDeriv_one] at h
  exact h

/-- First iterated derivative of `t ↦ Real.log (M t).det` on an open set `s` where `M` is `C^4`
and positive definite. -/
theorem iteratedDeriv_one_log_det {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) (hpos : ∀ t ∈ s, (M t).PosDef)
    (hw : w ∈ s) :
    iteratedDeriv 1 (fun t ↦ Real.log (M t).det) w = ((M w)⁻¹ * deriv M w).trace := by
  have hM0 : DifferentiableAt ℝ M w := by
    simpa only [iteratedDeriv_zero] using
      differentiableAt_iteratedDeriv_of_contDiffAt hs hM (by decide : 0 < 4) hw
  rw [iteratedDeriv_one]
  exact deriv_log_det hM0 (hpos w hw)

/-- Second iterated derivative of `t ↦ Real.log (M t).det` on an open set `s` where `M` is `C^4`
and positive definite. -/
theorem iteratedDeriv_two_log_det {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) (hpos : ∀ t ∈ s, (M t).PosDef)
    (hw : w ∈ s) :
    iteratedDeriv 2 (fun t ↦ Real.log (M t).det) w =
      (-((M w)⁻¹ * deriv M w) ^ 2 + (M w)⁻¹ * iteratedDeriv 2 M w).trace := by
  have heq : iteratedDeriv 1 (fun t ↦ Real.log (M t).det) =ᶠ[𝓝 w]
      fun t ↦ ((M t)⁻¹ * deriv M t).trace :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hw) fun t ht ↦
      iteratedDeriv_one_log_det hs hM hpos ht
  have hA₁ : HasDerivAt (fun t ↦ (M t)⁻¹ * deriv M t)
      (-((M w)⁻¹ * deriv M w) ^ 2 + (M w)⁻¹ * iteratedDeriv 2 M w) w :=
    (hasDerivAt_inv_mul_deriv hs hM hpos hw).congr_deriv (by rw [sq])
  rw [iteratedDeriv_succ]
  exact (hA₁.matrix_trace.congr_of_eventuallyEq heq).deriv

/-- Third iterated derivative of `t ↦ Real.log (M t).det` on an open set `s` where `M` is `C^4`
and positive definite. -/
theorem iteratedDeriv_three_log_det {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) (hpos : ∀ t ∈ s, (M t).PosDef)
    (hw : w ∈ s) :
    iteratedDeriv 3 (fun t ↦ Real.log (M t).det) w =
      (2 • ((M w)⁻¹ * deriv M w) ^ 3 -
        3 • ((M w)⁻¹ * deriv M w) * ((M w)⁻¹ * iteratedDeriv 2 M w) +
        (M w)⁻¹ * iteratedDeriv 3 M w).trace := by
  let A₁ : ℝ → Matrix ι ι ℝ := fun t ↦ (M t)⁻¹ * deriv M t
  let A₂ : ℝ → Matrix ι ι ℝ := fun t ↦ (M t)⁻¹ * iteratedDeriv 2 M t
  let X : Matrix ι ι ℝ := A₁ w
  let Y : Matrix ι ι ℝ := A₂ w
  let Z : Matrix ι ι ℝ := (M w)⁻¹ * iteratedDeriv 3 M w
  have heq : iteratedDeriv 2 (fun t ↦ Real.log (M t).det) =ᶠ[𝓝 w]
      fun t ↦ (-A₁ t ^ 2 + A₂ t).trace :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hw) fun t ht ↦
      iteratedDeriv_two_log_det hs hM hpos ht
  have hA₁ : HasDerivAt A₁ (-(X * X) + Y) w :=
    hasDerivAt_inv_mul_deriv hs hM hpos hw
  have hA₂ : HasDerivAt A₂ (-(X * Y) + Z) w :=
    hasDerivAt_inv_mul_iteratedDeriv hs hM hpos (by decide : 2 < 4) hw
  have hsq : HasDerivAt (fun t ↦ -A₁ t ^ 2 + A₂ t)
      (-((-(X * X) + Y) * X + X * (-(X * X) + Y)) + (-(X * Y) + Z)) w :=
    ((hA₁.fun_mul hA₁).neg.fun_add hA₂).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.neg_apply, sq])
  rw [iteratedDeriv_succ, (hsq.matrix_trace.congr_of_eventuallyEq heq).deriv]
  change (-((-(X * X) + Y) * X + X * (-(X * X) + Y)) + (-(X * Y) + Z)).trace =
    (2 • X ^ 3 - 3 • X * Y + Z).trace
  have hcyc : (Y * X).trace = (X * Y).trace := trace_mul_cyclic₂ Y X
  have hpow : X ^ 3 = X * (X * X) := by rw [pow_succ, sq, mul_assoc]
  have hnsmul : ∀ (n : ℕ) (B : Matrix ι ι ℝ), (n • B).trace = (n : ℝ) * B.trace :=
    fun n B ↦ by rw [← nsmul_eq_mul]; exact (Matrix.traceAddMonoidHom ι ℝ).map_nsmul n B
  rw [hpow]
  simp only [neg_mul, mul_neg, mul_add, add_mul, neg_add_rev, neg_neg, sub_eq_add_neg,
    smul_mul_assoc, mul_assoc]
  simp only [Matrix.trace_add, Matrix.trace_neg, hnsmul, hcyc]
  ring

/-- Fourth iterated derivative of `t ↦ Real.log (M t).det` on an open set `s` where `M` is `C^4`
and positive definite. -/
theorem iteratedDeriv_four_log_det {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hM : ∀ t ∈ s, ContDiffAt ℝ 4 M t) (hpos : ∀ t ∈ s, (M t).PosDef)
    (hw : w ∈ s) :
    iteratedDeriv 4 (fun t ↦ Real.log (M t).det) w =
      (-6 • ((M w)⁻¹ * deriv M w) ^ 4 +
        12 • ((M w)⁻¹ * deriv M w) ^ 2 * ((M w)⁻¹ * iteratedDeriv 2 M w) -
        3 • ((M w)⁻¹ * iteratedDeriv 2 M w) ^ 2 -
        4 • ((M w)⁻¹ * deriv M w) * ((M w)⁻¹ * iteratedDeriv 3 M w) +
        (M w)⁻¹ * iteratedDeriv 4 M w).trace := by
  let A₁ : ℝ → Matrix ι ι ℝ := fun t ↦ (M t)⁻¹ * deriv M t
  let A₂ : ℝ → Matrix ι ι ℝ := fun t ↦ (M t)⁻¹ * iteratedDeriv 2 M t
  let A₃ : ℝ → Matrix ι ι ℝ := fun t ↦ (M t)⁻¹ * iteratedDeriv 3 M t
  let X : Matrix ι ι ℝ := A₁ w
  let Y : Matrix ι ι ℝ := A₂ w
  let Z : Matrix ι ι ℝ := A₃ w
  let W : Matrix ι ι ℝ := (M w)⁻¹ * iteratedDeriv 4 M w
  have heq : iteratedDeriv 3 (fun t ↦ Real.log (M t).det) =ᶠ[𝓝 w]
      fun t ↦ (2 • A₁ t ^ 3 - 3 • A₁ t * A₂ t + A₃ t).trace :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hw) fun t ht ↦
      iteratedDeriv_three_log_det hs hM hpos ht
  have hA₁ : HasDerivAt A₁ (-(X * X) + Y) w :=
    hasDerivAt_inv_mul_deriv hs hM hpos hw
  have hA₂ : HasDerivAt A₂ (-(X * Y) + Z) w :=
    hasDerivAt_inv_mul_iteratedDeriv hs hM hpos (by decide : 2 < 4) hw
  have hA₃ : HasDerivAt A₃ (-(X * Z) + W) w :=
    hasDerivAt_inv_mul_iteratedDeriv hs hM hpos (by decide : 3 < 4) hw
  have hcube : HasDerivAt (fun t ↦ 2 • (A₁ t * (A₁ t * A₁ t)))
      (2 • ((-(X * X) + Y) * (X * X) + X * ((-(X * X) + Y) * X + X * (-(X * X) + Y)))) w :=
    (hA₁.fun_mul (hA₁.fun_mul hA₁)).const_smul (2 : ℕ)
  have hprod : HasDerivAt (fun t ↦ (3 • A₁ t) * A₂ t)
      ((3 • (-(X * X) + Y)) * Y + (3 • X) * (-(X * Y) + Z)) w :=
    (hA₁.const_smul (3 : ℕ)).fun_mul hA₂
  have hall : HasDerivAt (fun t ↦ 2 • A₁ t ^ 3 - 3 • A₁ t * A₂ t + A₃ t)
      (2 • ((-(X * X) + Y) * (X * X) + X * ((-(X * X) + Y) * X + X * (-(X * X) + Y))) -
        ((3 • (-(X * X) + Y)) * Y + (3 • X) * (-(X * Y) + Z)) + (-(X * Z) + W)) w :=
    ((hcube.fun_sub hprod).fun_add hA₃).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [pow_succ, sq, mul_assoc])
  rw [iteratedDeriv_succ, (hall.matrix_trace.congr_of_eventuallyEq heq).deriv]
  change (2 • ((-(X * X) + Y) * (X * X) + X * ((-(X * X) + Y) * X + X * (-(X * X) + Y))) -
        ((3 • (-(X * X) + Y)) * Y + (3 • X) * (-(X * Y) + Z)) + (-(X * Z) + W)).trace =
      (-6 • X ^ 4 + 12 • X ^ 2 * Y - 3 • Y ^ 2 - 4 • X * Z + W).trace
  have hcyc1 : (Y * (X * X)).trace = (X * (X * Y)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_cyclic₃ Y X X, Matrix.mul_assoc]
  have hcyc2 : (X * (Y * X)).trace = (X * (X * Y)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_cyclic₃ X Y X, Matrix.mul_assoc, hcyc1]
  have hpow2X : X ^ 2 = X * X := sq X
  have hpow2Y : Y ^ 2 = Y * Y := sq Y
  have hpow4X : X ^ 4 = X * (X * (X * X)) := by rw [pow_succ, pow_succ, sq, mul_assoc, mul_assoc]
  have hnsmul : ∀ (n : ℕ) (B : Matrix ι ι ℝ), (n • B).trace = (n : ℝ) * B.trace :=
    fun n B ↦ by rw [← nsmul_eq_mul]; exact (Matrix.traceAddMonoidHom ι ℝ).map_nsmul n B
  have hzsmul : ∀ (z : ℤ) (B : Matrix ι ι ℝ), (z • B).trace = (z : ℝ) * B.trace :=
    fun z B ↦ by rw [← zsmul_eq_mul]; exact (Matrix.traceAddMonoidHom ι ℝ).map_zsmul z B
  rw [hpow4X, hpow2X, hpow2Y]
  simp only [smul_mul_assoc, neg_mul, mul_neg, mul_add, add_mul,
    neg_add_rev, neg_neg, sub_eq_add_neg, smul_add, smul_neg, mul_assoc]
  simp only [Matrix.trace_add, Matrix.trace_neg, hnsmul, hzsmul, Int.cast_neg,
    Int.cast_ofNat, hcyc1, hcyc2]
  ring

end GeneralHigherOrderLogDet

/-! ### Derivatives of the Fused Covariance Log-Determinant Objective -/

section FusedObjectiveDerivatives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eqOn_log_det_fused {P₁ P₂ : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hpos₁ : ∀ t ∈ s, (P₁ t).PosDef) (hpos₂ : ∀ t ∈ s, (P₂ t).PosDef) :
    Set.EqOn (fun t ↦ Real.log (((P₁ t)⁻¹ + (P₂ t)⁻¹)⁻¹).det)
      (fun t ↦ Real.log (P₁ t).det + Real.log (P₂ t).det - Real.log (P₁ t + P₂ t).det) s :=
  fun t ht ↦ log_det_fusedMatrix_eq (hpos₁ t ht) (hpos₂ t ht)

private lemma iteratedDeriv_log_det_fused_split {P₁ P₂ : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hP₁ : ∀ t ∈ s, ContDiffAt ℝ 4 P₁ t)
    (hP₂ : ∀ t ∈ s, ContDiffAt ℝ 4 P₂ t) (hpos₁ : ∀ t ∈ s, (P₁ t).PosDef)
    (hpos₂ : ∀ t ∈ s, (P₂ t).PosDef) {k : ℕ} (hk : (k : ℕ∞ω) ≤ 4)
    {w : ℝ} (hw : w ∈ s) :
    iteratedDeriv k (fun t ↦ Real.log (((P₁ t)⁻¹ + (P₂ t)⁻¹)⁻¹).det) w =
      iteratedDeriv k (fun t ↦ Real.log (P₁ t).det) w +
        iteratedDeriv k (fun t ↦ Real.log (P₂ t).det) w -
        iteratedDeriv k (fun t ↦ Real.log (P₁ t + P₂ t).det) w := by
  have hc₁ : ContDiffAt ℝ k (fun t ↦ Real.log (P₁ t).det) w :=
    (contDiffAt_log_det (hP₁ w hw) (hpos₁ w hw)).of_le hk
  have hc₂ : ContDiffAt ℝ k (fun t ↦ Real.log (P₂ t).det) w :=
    (contDiffAt_log_det (hP₂ w hw) (hpos₂ w hw)).of_le hk
  have hc₃ : ContDiffAt ℝ k (fun t ↦ Real.log (P₁ t + P₂ t).det) w :=
    (contDiffAt_log_det ((hP₁ w hw).add (hP₂ w hw)) ((hpos₁ w hw).add (hpos₂ w hw))).of_le hk
  rw [(eqOn_log_det_fused hpos₁ hpos₂).iteratedDeriv_of_isOpen hs k hw,
    iteratedDeriv_fun_sub (hc₁.add hc₂) hc₃, iteratedDeriv_fun_add hc₁ hc₂]

/-- First-order derivative of `w ↦ Real.log (((P₁ w)⁻¹ + (P₂ w)⁻¹)⁻¹).det` on an open set `s`
where `P₁` and `P₂` are `C^4` and positive definite. -/
theorem iteratedDeriv_one_log_det_fused {P₁ P₂ : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hP₁ : ∀ t ∈ s, ContDiffAt ℝ 4 P₁ t)
    (hP₂ : ∀ t ∈ s, ContDiffAt ℝ 4 P₂ t) (hpos₁ : ∀ t ∈ s, (P₁ t).PosDef)
    (hpos₂ : ∀ t ∈ s, (P₂ t).PosDef) (hw : w ∈ s) :
    let P₃ : ℝ → Matrix ι ι ℝ := fun t ↦ P₁ t + P₂ t
    let P : ℝ → Matrix ι ι ℝ := fun t ↦ ((P₁ t)⁻¹ + (P₂ t)⁻¹)⁻¹
    iteratedDeriv 1 (fun t ↦ Real.log (P t).det) w =
      ((P₁ w)⁻¹ * deriv P₁ w + (P₂ w)⁻¹ * deriv P₂ w - (P₃ w)⁻¹ * deriv P₃ w).trace := by
  intro P₃ P
  have hP₃ : ∀ t ∈ s, ContDiffAt ℝ 4 P₃ t := fun t ht ↦ (hP₁ t ht).add (hP₂ t ht)
  have hpos₃ : ∀ t ∈ s, (P₃ t).PosDef := fun t ht ↦ (hpos₁ t ht).add (hpos₂ t ht)
  rw [iteratedDeriv_log_det_fused_split hs hP₁ hP₂ hpos₁ hpos₂ (by decide) hw,
    iteratedDeriv_one_log_det hs hP₁ hpos₁ hw,
    iteratedDeriv_one_log_det hs hP₂ hpos₂ hw,
    iteratedDeriv_one_log_det hs hP₃ hpos₃ hw,
    ← Matrix.trace_add, ← Matrix.trace_sub]

/-- Second-order derivative of `w ↦ Real.log (((P₁ w)⁻¹ + (P₂ w)⁻¹)⁻¹).det` on an open set `s`
where `P₁` and `P₂` are `C^4` and positive definite. -/
theorem iteratedDeriv_two_log_det_fused {P₁ P₂ : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hP₁ : ∀ t ∈ s, ContDiffAt ℝ 4 P₁ t)
    (hP₂ : ∀ t ∈ s, ContDiffAt ℝ 4 P₂ t) (hpos₁ : ∀ t ∈ s, (P₁ t).PosDef)
    (hpos₂ : ∀ t ∈ s, (P₂ t).PosDef) (hw : w ∈ s) :
    let P₃ : ℝ → Matrix ι ι ℝ := fun t ↦ P₁ t + P₂ t
    let P : ℝ → Matrix ι ι ℝ := fun t ↦ ((P₁ t)⁻¹ + (P₂ t)⁻¹)⁻¹
    iteratedDeriv 2 (fun t ↦ Real.log (P t).det) w =
      (-((P₁ w)⁻¹ * deriv P₁ w) ^ 2 + (P₁ w)⁻¹ * iteratedDeriv 2 P₁ w -
        ((P₂ w)⁻¹ * deriv P₂ w) ^ 2 + (P₂ w)⁻¹ * iteratedDeriv 2 P₂ w +
        ((P₃ w)⁻¹ * deriv P₃ w) ^ 2 - (P₃ w)⁻¹ * iteratedDeriv 2 P₃ w).trace := by
  intro P₃ P
  have hP₃ : ∀ t ∈ s, ContDiffAt ℝ 4 P₃ t := fun t ht ↦ (hP₁ t ht).add (hP₂ t ht)
  have hpos₃ : ∀ t ∈ s, (P₃ t).PosDef := fun t ht ↦ (hpos₁ t ht).add (hpos₂ t ht)
  rw [iteratedDeriv_log_det_fused_split hs hP₁ hP₂ hpos₁ hpos₂ (by decide) hw,
    iteratedDeriv_two_log_det hs hP₁ hpos₁ hw,
    iteratedDeriv_two_log_det hs hP₂ hpos₂ hw,
    iteratedDeriv_two_log_det hs hP₃ hpos₃ hw,
    ← Matrix.trace_add, ← Matrix.trace_sub]
  congr 1
  abel

/-- Third-order derivative of `w ↦ Real.log (((P₁ w)⁻¹ + (P₂ w)⁻¹)⁻¹).det` on an open set `s`
where `P₁` and `P₂` are `C^4` and positive definite. -/
theorem iteratedDeriv_three_log_det_fused {P₁ P₂ : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hP₁ : ∀ t ∈ s, ContDiffAt ℝ 4 P₁ t)
    (hP₂ : ∀ t ∈ s, ContDiffAt ℝ 4 P₂ t) (hpos₁ : ∀ t ∈ s, (P₁ t).PosDef)
    (hpos₂ : ∀ t ∈ s, (P₂ t).PosDef) (hw : w ∈ s) :
    let P₃ : ℝ → Matrix ι ι ℝ := fun t ↦ P₁ t + P₂ t
    let P : ℝ → Matrix ι ι ℝ := fun t ↦ ((P₁ t)⁻¹ + (P₂ t)⁻¹)⁻¹
    iteratedDeriv 3 (fun t ↦ Real.log (P t).det) w =
      (2 • ((P₁ w)⁻¹ * deriv P₁ w) ^ 3 -
          3 • ((P₁ w)⁻¹ * deriv P₁ w) * ((P₁ w)⁻¹ * iteratedDeriv 2 P₁ w) +
          (P₁ w)⁻¹ * iteratedDeriv 3 P₁ w +
        2 • ((P₂ w)⁻¹ * deriv P₂ w) ^ 3 -
          3 • ((P₂ w)⁻¹ * deriv P₂ w) * ((P₂ w)⁻¹ * iteratedDeriv 2 P₂ w) +
          (P₂ w)⁻¹ * iteratedDeriv 3 P₂ w -
        2 • ((P₃ w)⁻¹ * deriv P₃ w) ^ 3 +
          3 • ((P₃ w)⁻¹ * deriv P₃ w) * ((P₃ w)⁻¹ * iteratedDeriv 2 P₃ w) -
          (P₃ w)⁻¹ * iteratedDeriv 3 P₃ w).trace := by
  intro P₃ P
  have hP₃ : ∀ t ∈ s, ContDiffAt ℝ 4 P₃ t := fun t ht ↦ (hP₁ t ht).add (hP₂ t ht)
  have hpos₃ : ∀ t ∈ s, (P₃ t).PosDef := fun t ht ↦ (hpos₁ t ht).add (hpos₂ t ht)
  rw [iteratedDeriv_log_det_fused_split hs hP₁ hP₂ hpos₁ hpos₂ (by decide) hw,
    iteratedDeriv_three_log_det hs hP₁ hpos₁ hw,
    iteratedDeriv_three_log_det hs hP₂ hpos₂ hw,
    iteratedDeriv_three_log_det hs hP₃ hpos₃ hw,
    ← Matrix.trace_add, ← Matrix.trace_sub]
  congr 1
  abel

/-- Fourth-order derivative of `w ↦ Real.log (((P₁ w)⁻¹ + (P₂ w)⁻¹)⁻¹).det` on an open set `s`
where `P₁` and `P₂` are `C^4` and positive definite. -/
theorem iteratedDeriv_four_log_det_fused {P₁ P₂ : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : IsOpen s) (hP₁ : ∀ t ∈ s, ContDiffAt ℝ 4 P₁ t)
    (hP₂ : ∀ t ∈ s, ContDiffAt ℝ 4 P₂ t) (hpos₁ : ∀ t ∈ s, (P₁ t).PosDef)
    (hpos₂ : ∀ t ∈ s, (P₂ t).PosDef) (hw : w ∈ s) :
    let P₃ : ℝ → Matrix ι ι ℝ := fun t ↦ P₁ t + P₂ t
    let P : ℝ → Matrix ι ι ℝ := fun t ↦ ((P₁ t)⁻¹ + (P₂ t)⁻¹)⁻¹
    iteratedDeriv 4 (fun t ↦ Real.log (P t).det) w =
      (-6 • ((P₁ w)⁻¹ * deriv P₁ w) ^ 4 +
          12 • ((P₁ w)⁻¹ * deriv P₁ w) ^ 2 * ((P₁ w)⁻¹ * iteratedDeriv 2 P₁ w) -
          3 • ((P₁ w)⁻¹ * iteratedDeriv 2 P₁ w) ^ 2 -
          4 • ((P₁ w)⁻¹ * deriv P₁ w) * ((P₁ w)⁻¹ * iteratedDeriv 3 P₁ w) +
          (P₁ w)⁻¹ * iteratedDeriv 4 P₁ w -
        6 • ((P₂ w)⁻¹ * deriv P₂ w) ^ 4 +
          12 • ((P₂ w)⁻¹ * deriv P₂ w) ^ 2 * ((P₂ w)⁻¹ * iteratedDeriv 2 P₂ w) -
          3 • ((P₂ w)⁻¹ * iteratedDeriv 2 P₂ w) ^ 2 -
          4 • ((P₂ w)⁻¹ * deriv P₂ w) * ((P₂ w)⁻¹ * iteratedDeriv 3 P₂ w) +
          (P₂ w)⁻¹ * iteratedDeriv 4 P₂ w +
        6 • ((P₃ w)⁻¹ * deriv P₃ w) ^ 4 -
          12 • ((P₃ w)⁻¹ * deriv P₃ w) ^ 2 * ((P₃ w)⁻¹ * iteratedDeriv 2 P₃ w) +
          3 • ((P₃ w)⁻¹ * iteratedDeriv 2 P₃ w) ^ 2 +
          4 • ((P₃ w)⁻¹ * deriv P₃ w) * ((P₃ w)⁻¹ * iteratedDeriv 3 P₃ w) -
          (P₃ w)⁻¹ * iteratedDeriv 4 P₃ w).trace := by
  intro P₃ P
  have hP₃ : ∀ t ∈ s, ContDiffAt ℝ 4 P₃ t := fun t ht ↦ (hP₁ t ht).add (hP₂ t ht)
  have hpos₃ : ∀ t ∈ s, (P₃ t).PosDef := fun t ht ↦ (hpos₁ t ht).add (hpos₂ t ht)
  rw [iteratedDeriv_log_det_fused_split hs hP₁ hP₂ hpos₁ hpos₂ (by decide) hw,
    iteratedDeriv_four_log_det hs hP₁ hpos₁ hw,
    iteratedDeriv_four_log_det hs hP₂ hpos₂ hw,
    iteratedDeriv_four_log_det hs hP₃ hpos₃ hw,
    ← Matrix.trace_add, ← Matrix.trace_sub]
  congr 1
  abel

end FusedObjectiveDerivatives

end Papers.arxiv_2606_09505
