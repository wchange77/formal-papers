module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Pozza and Niel Van Buggenhout,
   "A \star-product solver with spectral accuracy for non-autonomous ordinary differential
   equations", arXiv:2209.15533 (v1, text.tex), https://arxiv.org/abs/2209.15533. Original paper
   copyright (c) 2022 Stefano Pozza and Niel Van Buggenhout, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2209_15533.LegendreDiscretization

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite-Basis Matrix Algebra and Discrete $\star$-Resolvent

Formalizes Section 3.4 and Table 2 of Stefano
Pozza and Niel Van Buggenhout, *"A $\star$-product solver with spectral accuracy for non-autonomous
ordinary differential equations"*, `arXiv:2209.15533v1`:

1. **Exactness of the finite-basis $\star$-product (`integral_bivariateLegendreApprox_mul`)**: on
   degree-`< M` bivariate orthonormal Legendre expansions `bivariateLegendreApprox A t s`, the
   Volterra $\star$-convolution integral over `τ ∈ [-1, 1]` corresponds to the matrix product
   `A * B`, pointwise addition/subtraction/scalar multiplication correspond to matrix operations,
   and `1 : Matrix (Fin M) (Fin M) ℂ` represents the truncated reproducing Dirac kernel.
2. **Discrete $\star$-resolvent (`matrixStarResolvent`)**: `R(F_M) = (I_M - F_M)⁻¹` satisfies the
   left and right discrete $\star$-resolvent kernel identities against `1 - F_M` when
   `IsUnit (1 - F_M)` (`integral_bivariateLegendreApprox_one_sub_mul_resolvent`,
   `integral_bivariateLegendreApprox_resolvent_mul_one_sub`).
3. **Approximate bivariate ODE solution matrix (`approxODEMatrix`)**:
   `U^{(N)}_M = H_M (I_M - F^{(N)}_M)⁻¹` realizes the $\star$-convolution of `H_M` with
   `R(F^{(N)}_M)` and factors at `s = -1` through `H_M ((I_M - F^{(N)}_M)⁻¹ p(-1))`.

## Main declarations

* `integral_bivariateLegendreApprox_mul`, `bivariateLegendreApprox_zero`,
  `bivariateLegendreApprox_add`, `bivariateLegendreApprox_sub`, `bivariateLegendreApprox_smul`,
  `bivariateLegendreApprox_one`, `integral_bivariateLegendreApprox_one_left`,
  `integral_bivariateLegendreApprox_one_right`.
* `matrixStarResolvent`, `matrixStarResolvent_def`, `matrixStarResolvent_zero`,
  `one_sub_mul_matrixStarResolvent`, `matrixStarResolvent_mul_one_sub`,
  `isUnit_matrixStarResolvent`, `matrixStarResolvent_eq_one_add_mul`,
  `matrixStarResolvent_eq_one_add_mul_right`,
  `integral_bivariateLegendreApprox_one_sub_mul_resolvent`,
  `integral_bivariateLegendreApprox_resolvent_mul_one_sub`.
* `approxODEMatrix`, `approxODEMatrix_def`, `approxODEMatrix_zero_left`,
  `bivariateLegendreApprox_approxODEMatrix`, `bivariateLegendreApprox_approxODEMatrix_neg_one`.

## Source correspondence

* `text.tex` (`arXiv:2209.15533v1`, Section 3.4,
  `\label{sec:finBasis}` and Table 2 `\label{table:matrixOps}`, lines 281–333):
  - Matrix product correspondence `Q_M = F_M G_M` (lines 284–311):
    `integral_bivariateLegendreApprox_mul`.
  - Addition, identity `I_M`, and resolvent `R(F_M) = (I_M - F_M)^{-1}` (Table 2, lines 322–326):
    `bivariateLegendreApprox_add` through `integral_bivariateLegendreApprox_resolvent_mul_one_sub`.
  - Approximate ODE solution `U^{(N)}_M = H_M (I_M - F^{(N)}_M)^{-1}` (line 315 & Table 2
    line 328): `approxODEMatrix` through `bivariateLegendreApprox_approxODEMatrix_neg_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Papers.arxiv_2209_15533

open Polynomial

private lemma continuous_ofReal_eval_orthonormalLegendre_aux (k : ℕ) :
    Continuous (fun τ : ℝ ↦ (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (orthonormalLegendre k).continuous

private lemma integral_ofReal_orthonormalLegendre_mul_aux (j k : ℕ) :
    (∫ τ in (-1 : ℝ)..1,
        (((orthonormalLegendre j).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) =
      if j = k then 1 else 0 := by
  have hfun : (fun τ : ℝ ↦
        (((orthonormalLegendre j).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) =
      fun τ : ℝ ↦ (((orthonormalLegendre j).eval τ * (orthonormalLegendre k).eval τ : ℝ) : ℂ) := by
    ext τ; push_cast; rfl
  rw [hfun, intervalIntegral.integral_ofReal, integral_orthonormalLegendre_mul]
  split_ifs <;> simp

/-! ### Finite-Basis $\star$-Algebra Discretization and Discrete Resolvent -/

section FiniteBasisStarAlgebra

/-- **Exactness of the $\star$-product on finite bivariate Legendre expansions**: for any
`A B : Matrix (Fin M) (Fin M) ℂ` and `t s : ℝ`, the $\star$-convolution integral over `τ ∈ [-1, 1]`
maps `(A, B)` to the matrix product `A * B`. -/
theorem integral_bivariateLegendreApprox_mul {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) :
    ∫ τ in (-1 : ℝ)..1,
      bivariateLegendreApprox A t τ * bivariateLegendreApprox B τ s =
      bivariateLegendreApprox (A * B) t s := by
  have hfun : (fun τ : ℝ ↦ bivariateLegendreApprox A t τ * bivariateLegendreApprox B τ s) =
      fun τ : ℝ ↦ ∑ k : Fin M, ∑ l : Fin M, ∑ m : Fin M, ∑ n : Fin M,
        (A k l * B m n * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
            (((orthonormalLegendre n.val).eval s : ℝ) : ℂ)) *
          ((((orthonormalLegendre l.val).eval τ : ℝ) : ℂ) *
            (((orthonormalLegendre m.val).eval τ : ℝ) : ℂ)) := by
    ext τ; rw [bivariateLegendreApprox_eq_sum, bivariateLegendreApprox_eq_sum, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_mul]; refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun n _ ↦ by ring
  have hcont : ∀ (k l m n : Fin M), Continuous (fun τ : ℝ ↦
      (A k l * B m n * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
          (((orthonormalLegendre n.val).eval s : ℝ) : ℂ)) *
        ((((orthonormalLegendre l.val).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre m.val).eval τ : ℝ) : ℂ))) := fun k l m n ↦
    ((continuous_ofReal_eval_orthonormalLegendre_aux l.val).mul
      (continuous_ofReal_eval_orthonormalLegendre_aux m.val)).const_mul _
  rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦
      (continuous_finsetSum univ fun l _ ↦ continuous_finsetSum univ fun m _ ↦
        continuous_finsetSum univ fun n _ ↦ hcont k l m n).intervalIntegrable (-1) 1]
  have hout : ∀ k : Fin M,
      (∫ τ in (-1 : ℝ)..1, ∑ l : Fin M, ∑ m : Fin M, ∑ n : Fin M,
          (A k l * B m n * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
              (((orthonormalLegendre n.val).eval s : ℝ) : ℂ)) *
            ((((orthonormalLegendre l.val).eval τ : ℝ) : ℂ) *
              (((orthonormalLegendre m.val).eval τ : ℝ) : ℂ))) =
        ∑ l : Fin M, ∑ m : Fin M, ∑ n : Fin M,
          A k l * B m n * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
            (((orthonormalLegendre n.val).eval s : ℝ) : ℂ) *
            (if l.val = m.val then (1 : ℂ) else 0) := fun k ↦ by
    rw [intervalIntegral.integral_finsetSum fun l _ ↦
        (continuous_finsetSum univ fun m _ ↦
          continuous_finsetSum univ fun n _ ↦ hcont k l m n).intervalIntegrable (-1) 1]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
        (continuous_finsetSum univ fun n _ ↦ hcont k l m n).intervalIntegrable (-1) 1]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hcont k l m n).intervalIntegrable (-1) 1]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_ofReal_orthonormalLegendre_mul_aux]
  simp_rw [hout]
  rw [bivariateLegendreApprox_eq_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hcollapse : ∀ l : Fin M,
      (∑ m : Fin M, ∑ n : Fin M,
          A k l * B m n * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
            (((orthonormalLegendre n.val).eval s : ℝ) : ℂ) *
            (if l.val = m.val then (1 : ℂ) else 0)) =
        ∑ n : Fin M, A k l * B l n * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
          (((orthonormalLegendre n.val).eval s : ℝ) : ℂ) := fun l ↦ by
    rw [sum_eq_single l
      (fun m _ hml ↦ sum_eq_zero fun n _ ↦ by
        have hv : l.val ≠ m.val := fun h ↦ hml (Fin.ext h.symm); simp [hv])
      (fun hnot ↦ (hnot (mem_univ l)).elim)]
    simp
  simp_rw [hcollapse]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ by simp only [Matrix.mul_apply, sum_mul]

@[simp] theorem bivariateLegendreApprox_zero (M : ℕ) (t s : ℝ) :
    bivariateLegendreApprox (0 : Matrix (Fin M) (Fin M) ℂ) t s = 0 := by
  simp [bivariateLegendreApprox_apply]

/-- Addition homomorphism for `bivariateLegendreApprox`. -/
theorem bivariateLegendreApprox_add {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) :
    bivariateLegendreApprox (A + B) t s =
      bivariateLegendreApprox A t s + bivariateLegendreApprox B t s := by
  simp [bivariateLegendreApprox_apply, Matrix.add_mulVec, dotProduct_add]

/-- Subtraction homomorphism for `bivariateLegendreApprox`. -/
theorem bivariateLegendreApprox_sub {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) :
    bivariateLegendreApprox (A - B) t s =
      bivariateLegendreApprox A t s - bivariateLegendreApprox B t s := by
  simp [bivariateLegendreApprox_apply, Matrix.sub_mulVec, dotProduct_sub]

/-- Scalar-multiplication homomorphism for `bivariateLegendreApprox`. -/
theorem bivariateLegendreApprox_smul {M : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) :
    bivariateLegendreApprox (c • A) t s = c * bivariateLegendreApprox A t s := by
  simp [bivariateLegendreApprox_apply, Matrix.smul_mulVec]

/-- Truncated reproducing Dirac kernel represented by the `M × M` identity matrix:
`bivariateLegendreApprox 1 t s = ∑_{k < M} p_k(t) p_k(s)`. -/
theorem bivariateLegendreApprox_one (M : ℕ) (t s : ℝ) :
    bivariateLegendreApprox (1 : Matrix (Fin M) (Fin M) ℂ) t s =
      ∑ k : Fin M,
        (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
          (((orthonormalLegendre k.val).eval s : ℝ) : ℂ) := by
  simp [bivariateLegendreApprox_apply, dotProduct]

/-- Left $\star$-identity property of `bivariateLegendreApprox 1` on degree-`< M` bivariate
expansions. -/
theorem integral_bivariateLegendreApprox_one_left {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (t s : ℝ) :
    ∫ τ in (-1 : ℝ)..1,
      bivariateLegendreApprox (1 : Matrix (Fin M) (Fin M) ℂ) t τ *
        bivariateLegendreApprox A τ s = bivariateLegendreApprox A t s := by
  rw [integral_bivariateLegendreApprox_mul, Matrix.one_mul]

/-- Right $\star$-identity property of `bivariateLegendreApprox 1` on degree-`< M` bivariate
expansions. -/
theorem integral_bivariateLegendreApprox_one_right {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (t s : ℝ) :
    ∫ τ in (-1 : ℝ)..1,
      bivariateLegendreApprox A t τ *
        bivariateLegendreApprox (1 : Matrix (Fin M) (Fin M) ℂ) τ s =
      bivariateLegendreApprox A t s := by
  rw [integral_bivariateLegendreApprox_mul, Matrix.mul_one]

/-- Discrete matrix $\star$-resolvent `R(A) = (1 - A)⁻¹` approximating `R_⋆(f) = (1_⋆ - f)^{⋆-1}`.
-/
def matrixStarResolvent {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (1 - A)⁻¹

/-- Definitional expansion of `matrixStarResolvent`. -/
theorem matrixStarResolvent_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    matrixStarResolvent A = (1 - A)⁻¹ := (rfl)

@[simp] theorem matrixStarResolvent_zero (M : ℕ) :
    matrixStarResolvent (0 : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  rw [matrixStarResolvent_def, sub_zero, inv_one]

/-- Right inverse identity `(1 - A) * matrixStarResolvent A = 1` when `IsUnit (1 - A)`. -/
theorem one_sub_mul_matrixStarResolvent {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit (1 - A)) : (1 - A) * matrixStarResolvent A = 1 :=
  Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp hA)

/-- Left inverse identity `matrixStarResolvent A * (1 - A) = 1` when `IsUnit (1 - A)`. -/
theorem matrixStarResolvent_mul_one_sub {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit (1 - A)) : matrixStarResolvent A * (1 - A) = 1 :=
  Matrix.nonsing_inv_mul (1 - A) ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp hA)

/-- Invertibility of `matrixStarResolvent A` when `IsUnit (1 - A)`. -/
theorem isUnit_matrixStarResolvent {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit (1 - A)) : IsUnit (matrixStarResolvent A) :=
  ⟨⟨matrixStarResolvent A, 1 - A, matrixStarResolvent_mul_one_sub hA,
    one_sub_mul_matrixStarResolvent hA⟩, rfl⟩

/-- Left fixed-point / Neumann step `matrixStarResolvent A = 1 + A * matrixStarResolvent A` when
`IsUnit (1 - A)`. -/
theorem matrixStarResolvent_eq_one_add_mul {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit (1 - A)) : matrixStarResolvent A = 1 + A * matrixStarResolvent A := by
  have hmul := one_sub_mul_matrixStarResolvent hA
  rw [sub_mul, one_mul] at hmul; exact eq_add_of_sub_eq hmul

/-- Right fixed-point / Neumann step `matrixStarResolvent A = 1 + matrixStarResolvent A * A` when
`IsUnit (1 - A)`. -/
theorem matrixStarResolvent_eq_one_add_mul_right {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsUnit (1 - A)) : matrixStarResolvent A = 1 + matrixStarResolvent A * A := by
  have hmul := matrixStarResolvent_mul_one_sub hA
  rw [mul_sub, mul_one] at hmul; exact eq_add_of_sub_eq hmul

/-- **Discrete $\star$-resolvent kernel identity (right)**: when `IsUnit (1 - A)`, the
$\star$-convolution of `bivariateLegendreApprox (1 - A)` with
`bivariateLegendreApprox (matrixStarResolvent A)` equals the truncated Dirac kernel
`bivariateLegendreApprox 1`. -/
theorem integral_bivariateLegendreApprox_one_sub_mul_resolvent {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : IsUnit (1 - A)) (t s : ℝ) :
    ∫ τ in (-1 : ℝ)..1,
      bivariateLegendreApprox (1 - A) t τ *
        bivariateLegendreApprox (matrixStarResolvent A) τ s =
      bivariateLegendreApprox (1 : Matrix (Fin M) (Fin M) ℂ) t s := by
  rw [integral_bivariateLegendreApprox_mul, one_sub_mul_matrixStarResolvent hA]

/-- **Discrete $\star$-resolvent kernel identity (left)**: when `IsUnit (1 - A)`, the
$\star$-convolution of `bivariateLegendreApprox (matrixStarResolvent A)` with
`bivariateLegendreApprox (1 - A)` equals `bivariateLegendreApprox 1`. -/
theorem integral_bivariateLegendreApprox_resolvent_mul_one_sub {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : IsUnit (1 - A)) (t s : ℝ) :
    ∫ τ in (-1 : ℝ)..1,
      bivariateLegendreApprox (matrixStarResolvent A) t τ *
        bivariateLegendreApprox (1 - A) τ s =
      bivariateLegendreApprox (1 : Matrix (Fin M) (Fin M) ℂ) t s := by
  rw [integral_bivariateLegendreApprox_mul, matrixStarResolvent_mul_one_sub hA]

/-- Truncated `M × M` Legendre coefficient matrix
`U^{(N)}_M = H_M (I_M - F^{(N)}_M)⁻¹` representing the discretized $\star$-algebra solution
`u(t, s) = Θ(t - s) ⋆ R_⋆(f)(t, s)`. -/
def approxODEMatrix (c : ℕ → ℂ) (N M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  heavisideLegendreMatrix M * matrixStarResolvent (truncatedCoeffMatrix c N M)

/-- Definitional expansion of `approxODEMatrix`. -/
theorem approxODEMatrix_def (c : ℕ → ℂ) (N M : ℕ) :
    approxODEMatrix c N M =
      heavisideLegendreMatrix M * matrixStarResolvent (truncatedCoeffMatrix c N M) := (rfl)

@[simp] theorem approxODEMatrix_zero_left (c : ℕ → ℂ) (M : ℕ) :
    approxODEMatrix c 0 M = heavisideLegendreMatrix M := by
  rw [approxODEMatrix_def, truncatedCoeffMatrix_zero_left, matrixStarResolvent_zero, Matrix.mul_one]

/-- $\star$-convolution representation of `bivariateLegendreApprox (approxODEMatrix c N M)`. -/
theorem bivariateLegendreApprox_approxODEMatrix (c : ℕ → ℂ) (N M : ℕ) (t s : ℝ) :
    bivariateLegendreApprox (approxODEMatrix c N M) t s =
      ∫ τ in (-1 : ℝ)..1, bivariateLegendreApprox (heavisideLegendreMatrix M) t τ *
        bivariateLegendreApprox (matrixStarResolvent (truncatedCoeffMatrix c N M)) τ s := by
  rw [approxODEMatrix_def, integral_bivariateLegendreApprox_mul]

/-- Evaluating the bivariate approximation of `U^{(N)}_M` at the initial-time slice `s = -1`
factors through `H_M ((I_M - F^{(N)}_M)⁻¹ p(-1))`. -/
theorem bivariateLegendreApprox_approxODEMatrix_neg_one (c : ℕ → ℂ) (N M : ℕ) (t : ℝ) :
    bivariateLegendreApprox (approxODEMatrix c N M) t (-1) =
      dotProduct (legendreEvalVec M t) ((heavisideLegendreMatrix M).mulVec
        ((matrixStarResolvent (truncatedCoeffMatrix c N M)).mulVec (legendreEvalVec M (-1)))) := by
  rw [bivariateLegendreApprox_apply, approxODEMatrix_def, Matrix.mulVec_mulVec]

end FiniteBasisStarAlgebra

end Papers.arxiv_2209_15533
