module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang An, Chenhao Si, Ming Yan, Shiqian Ma,
   "AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural
   Networks", arXiv:2510.06684 (v1), https://arxiv.org/abs/2510.06684v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06684.Algorithms
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Curvature Balance and Linear Convergence on Quadratic Objectives

This module formalizes the quadratic curvature-balance convergence theory from Section 3.2 and
Appendix A.4 of Kang An, Chenhao Si, Ming Yan, and Shiqian Ma, *"AutoBalance: An Automatic
Balancing Framework for Training Physics-Informed Neural Networks"* (`arXiv:2510.06684v1`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Quadratic objectives & gradients**: `isSymm_transpose_mul_self`, `quadraticObj`,
  `quadraticGrad`, `hasGradientAt_quadraticObj`, `lossOne`, `lossTwo`, `compositeQuadraticLoss`,
  `hasGradientAt_lossOne`, `hasGradientAt_lossTwo`, `hasGradientAt_compositeQuadraticLoss`,
  `compositeQuadraticLoss_nonneg`, `compositeQuadraticLoss_eq_zero_iff`,
  `compositeQuadraticLoss_strict_min`.
* **Bounded initialization**: `IsBoundedInitWith`, `IsBoundedInit`, `isBoundedInitWith_def`,
  `isBoundedInit_def`, `IsBoundedInitWith.isBoundedInit`, `IsBoundedInitWith.smul_one_le_absDiag`,
  `IsBoundedInitWith.absDiag_le_smul_one`, `isBoundedInitWith_iff_loewner`,
  `IsBoundedInitWith.grad_ofLp_ne_zero`, `IsBoundedInitWith.ne_zero_of_one`,
  `IsBoundedInitWith.ne_zero_of_transpose_mul_self`, `maxEigenvalue_one`,
  `maxEigenvalue_transpose_mul_self_pos`, `maxEigenvalue_one_add_transpose_mul_self_pos`.
* **Spectral contraction & preconditioned operators**: `norm_one_sub_smul_toEuclideanLin_le`,
  `exists_unit_norm_one_sub_smul_ge_cond_ratio`, `optimalSpectralStepsize`,
  `optimalSpectralStepsize_def`, `optimalSpectralStepsize_pos`,
  `norm_one_sub_optimalSpectralStepsize_toEuclideanLin_le`,
  `exists_unit_norm_one_sub_optimalSpectralStepsize_eq`, `autoAdamWeightMatrix`,
  `autoAdamPrecondMatrix`, `autoAdamSymmPrecond`, `adamWeightMatrix`, `adamPrecondMatrix`,
  `adamSymmPrecond`, `autoAdamWeightMatrix_posDef`, `autoAdamSymmPrecond_posDef`,
  `adamWeightMatrix_posDef`, `adamSymmPrecond_posDef`, `adamSymmPrecond_eq_add`,
  `autoAdam_sqrtWeight_cond_eq`, `adam_sqrtWeight_cond_eq`,
  `noBiasAutoAdamRollout_quadratic_succ`, `noBiasAdamRollout_quadratic_succ`.
* **Theorem 1 & Corollary 1.1**: `IsWeightedLinearlyConvergent`,
  `isWeightedLinearlyConvergent_def`, `theorem_main_result_autoAdam`, `theorem_main_result_adam`,
  `corollary_condnum_autoAdam_cond_le`, `corollary_condnum_autoAdam_repaired`,
  `corollary_condnum_autoAdam_of_le`, `corollary_condnum_adam_cond_le`, `corollary_condnum_adam`,
  `corollary_condnum_printed_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2510.06684v1`):

* Section 3.2, Eq.: `quadraticObj`,
  `quadraticGrad`, `hasGradientAt_quadraticObj`, `lossOne`, `lossTwo`, `compositeQuadraticLoss`,
  `hasGradientAt_lossOne`, `hasGradientAt_lossTwo`, `hasGradientAt_compositeQuadraticLoss`,
  `compositeQuadraticLoss_nonneg`, `compositeQuadraticLoss_eq_zero_iff`.
* Section 3.2, Definition 1: `IsBoundedInitWith`, `IsBoundedInit`,
  `IsBoundedInitWith.smul_one_le_absDiag`, `IsBoundedInitWith.absDiag_le_smul_one`,
  `IsBoundedInitWith.grad_ofLp_ne_zero`.
* Section 3.2 & Appendix A.4, Theorem 1:
  `norm_one_sub_smul_toEuclideanLin_le`, `exists_unit_norm_one_sub_smul_ge_cond_ratio`,
  `optimalSpectralStepsize`, `autoAdamWeightMatrix`, `autoAdamPrecondMatrix`,
  `autoAdamSymmPrecond`, `adamWeightMatrix`, `adamPrecondMatrix`, `adamSymmPrecond`,
  `IsWeightedLinearlyConvergent`, `theorem_main_result_autoAdam`, `theorem_main_result_adam`,
  `theorem_main_result`.
* Section 3.2 & Appendix A.4, Corollary 1.1:
  `corollary_condnum_autoAdam_cond_le`, `corollary_condnum_autoAdam_repaired`,
  `corollary_condnum_autoAdam_of_le`, `corollary_condnum_adam_cond_le`, `corollary_condnum_adam`,
  `corollary_condnum_printed_counterexample`.

## Formalization Notes

* **Corollary 1.1 (`\label{cor:condnum}`, `arXiv:2510.06684v1`, Section 3.2, line 205)**:
  The printed statement of Corollary 1.1 Part 1 bounds the AutoAdam one-step convergence ratio by
  `(C_{1,2} / C_{1,1} + C_{2,2} / C_{2,1} - 1) / (C_{1,2} / C_{1,1} + C_{2,2} / C_{2,1} + 1)`.
  However, Appendix A.4 (`\label{append:coro_proof}`, line 998) derives the condition-number
  bound `\kappa \le C_{1,2} / C_{1,1} + C_{1,2} / C_{2,1}` using the lower bound
  `\lambda_{\min} \ge 1 / C_{1,2}` from `D_1^0 \preceq C_{1,2} I`, which places `C_{1,2}` rather
  than `C_{2,2}` in the second numerator. When `C_{1,2} > C_{2,2}`, the printed bound does not
  hold in general: `corollary_condnum_printed_counterexample` constructs an explicit invertible
  `2 \times 2` matrix `A` and initialization `w_0` satisfying all standing and bounded-init
  hypotheses with `C_{1,1} = 1`, `C_{1,2} = 5`, `C_{2,1} = 1 / 500`, and `C_{2,2} = 1 / 100`,
  for which `C_{1,2} / C_{1,1} + C_{2,2} / C_{2,1} = 10 < \kappa(M_{\mathrm{sym}})` and the
  one-step `W`-weighted contraction ratio at `w_0` strictly exceeds `9 / 11` for every step size
  `\eta \in \mathbb{R}`. The sharp repaired bound is formalized in
  `corollary_condnum_autoAdam_repaired`, and `corollary_condnum_autoAdam_of_le` proves that the
  printed formula holds under the additional assumption `C_{1,2} \le C_{2,2}`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
  Topology

namespace Papers.arxiv_2510_06684

section Helpers

variable {ι : Type*} [Fintype ι]

/-- Symmetry of the real Gram matrix `Aᵀ * A`. -/
theorem isSymm_transpose_mul_self (A : Matrix ι ι ℝ) : (Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma posSemidef_transpose_mul_self (A : Matrix ι ι ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dotProduct (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

private lemma isSymm_minEigenvalue_congr {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : A = B) : hA.minEigenvalue = hB.minEigenvalue := by subst h; rfl

private lemma isSymm_maxEigenvalue_congr {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

private lemma posDef_spectralCond_congr {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A = B) : hA.spectralCond = hB.spectralCond := by subst h; rfl

section DecidableHelpers

variable [DecidableEq ι]

private lemma toEuclideanLin_ofLp (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [inner_eq_dotProduct, toEuclideanLin_ofLp]

private lemma inner_toEuclideanLin_symm {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) : ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪H.toEuclideanLin x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_eq_dotProduct, toEuclideanLin_ofLp,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (by rw [toEuclideanLin_ofLp, Matrix.one_mulVec])

private lemma toEuclideanLin_add_apply (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (M + N).toEuclideanLin x = M.toEuclideanLin x + N.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (by simp only [WithLp.ofLp_add, toEuclideanLin_ofLp, Matrix.add_mulVec])

private lemma toEuclideanLin_sub_apply (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (M - N).toEuclideanLin x = M.toEuclideanLin x - N.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (by simp only [WithLp.ofLp_sub, toEuclideanLin_ofLp, Matrix.sub_mulVec])

private lemma toEuclideanLin_smul_apply (c : ℝ) (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (c • M).toEuclideanLin x = c • M.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (by simp only [WithLp.ofLp_smul, toEuclideanLin_ofLp, Matrix.smul_mulVec])

private lemma toEuclideanLin_mul_apply (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp only [toEuclideanLin_ofLp, Matrix.mulVec_mulVec])

private lemma dotProduct_inv_absDiag_mulVec {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) (c : ι → ℝ) :
    c ⬝ᵥ ((absDiag v)⁻¹ *ᵥ c) = ∑ i : ι, |v i|⁻¹ * c i ^ 2 := by
  rw [absDiag_inv_eq hv]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_invSqrtAbsDiag_mulVec_self (v : ι → ℝ) (c : ι → ℝ) :
    (invSqrtAbsDiag v *ᵥ c) ⬝ᵥ (invSqrtAbsDiag v *ᵥ c) = ∑ i : ι, |v i|⁻¹ * c i ^ 2 := by
  simp only [dotProduct, invSqrtAbsDiag_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : ((Real.sqrt |v i|)⁻¹ * c i) * ((Real.sqrt |v i|)⁻¹ * c i) =
      ((Real.sqrt |v i|) ^ 2)⁻¹ * c i ^ 2 := by ring
  rw [hsq, Real.sq_sqrt (abs_nonneg _)]

private lemma dotProduct_sandwich_invSqrtAbsDiag (v : ι → ℝ) (M : Matrix ι ι ℝ) (c : ι → ℝ) :
    c ⬝ᵥ ((invSqrtAbsDiag v * M * invSqrtAbsDiag v) *ᵥ c) =
      (invSqrtAbsDiag v *ᵥ c) ⬝ᵥ (M *ᵥ (invSqrtAbsDiag v *ᵥ c)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (invSqrtAbsDiag_isSymm v).eq]

private lemma invSqrt_sandwich_quad_upper {v : ι → ℝ} {M : Matrix ι ι ℝ} {L C : ℝ}
    (hL_pos : 0 < L) (hC_pos : 0 < C) (hv : ∀ i, C * L ≤ |v i|)
    (hM_quad : ∀ d : ι → ℝ, d ⬝ᵥ (M *ᵥ d) ≤ L * (d ⬝ᵥ d)) (c : ι → ℝ) :
    c ⬝ᵥ ((invSqrtAbsDiag v * M * invSqrtAbsDiag v) *ᵥ c) ≤ (1 / C) * (c ⬝ᵥ c) := by
  let d : ι → ℝ := invSqrtAbsDiag v *ᵥ c
  have hd_norm : d ⬝ᵥ d ≤ (C * L)⁻¹ * (c ⬝ᵥ c) := by
    rw [dotProduct_invSqrtAbsDiag_mulVec_self v c, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |v i|⁻¹ * c i ^ 2 ≤ (C * L)⁻¹ * c i ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hC_pos hL_pos) (hv i)) (sq_nonneg _)
      _ = (C * L)⁻¹ * (c i * c i) := by ring
  calc c ⬝ᵥ ((invSqrtAbsDiag v * M * invSqrtAbsDiag v) *ᵥ c)
      = d ⬝ᵥ (M *ᵥ d) := dotProduct_sandwich_invSqrtAbsDiag v M c
    _ ≤ L * (d ⬝ᵥ d) := hM_quad d
    _ ≤ L * ((C * L)⁻¹ * (c ⬝ᵥ c)) := mul_le_mul_of_nonneg_left hd_norm hL_pos.le
    _ = (1 / C) * (c ⬝ᵥ c) := by field_simp [hC_pos.ne', hL_pos.ne']

private lemma invSqrt_sandwich_quad_lower {v : ι → ℝ} {M : Matrix ι ι ℝ} {l U : ℝ}
    (hl_nn : 0 ≤ l) (hv_ne : ∀ i, v i ≠ 0) (hv : ∀ i, |v i| ≤ U)
    (hM_quad : ∀ d : ι → ℝ, l * (d ⬝ᵥ d) ≤ d ⬝ᵥ (M *ᵥ d)) (c : ι → ℝ) :
    (l / U) * (c ⬝ᵥ c) ≤ c ⬝ᵥ ((invSqrtAbsDiag v * M * invSqrtAbsDiag v) *ᵥ c) := by
  let d : ι → ℝ := invSqrtAbsDiag v *ᵥ c
  have hd_norm : U⁻¹ * (c ⬝ᵥ c) ≤ d ⬝ᵥ d := by
    rw [dotProduct_invSqrtAbsDiag_mulVec_self v c, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc U⁻¹ * (c i * c i) = U⁻¹ * c i ^ 2 := by ring
      _ ≤ |v i|⁻¹ * c i ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr (hv_ne i)) (hv i)) (sq_nonneg _)
  calc (l / U) * (c ⬝ᵥ c) = l * (U⁻¹ * (c ⬝ᵥ c)) := by ring
    _ ≤ l * (d ⬝ᵥ d) := mul_le_mul_of_nonneg_left hd_norm hl_nn
    _ ≤ d ⬝ᵥ (M *ᵥ d) := hM_quad d
    _ = c ⬝ᵥ ((invSqrtAbsDiag v * M * invSqrtAbsDiag v) *ᵥ c) :=
        (dotProduct_sandwich_invSqrtAbsDiag v M c).symm

end DecidableHelpers

end Helpers

/-! ### Quadratic Objectives, Fréchet Gradients, and Composite Loss -/

section QuadraticObjectives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic objective `f(w) = (1 / 2) * ⟪w, H w⟫_ℝ + ⟪h, w⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
def quadraticObj (H : Matrix ι ι ℝ) (h w : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2) * ⟪w, H.toEuclideanLin w⟫_ℝ + ⟪h, w⟫_ℝ

/-- Definitional unfolding of `quadraticObj`. -/
theorem quadraticObj_def (H : Matrix ι ι ℝ) (h w : EuclideanSpace ℝ ι) :
    quadraticObj H h w = (1 / 2) * ⟪w, H.toEuclideanLin w⟫_ℝ + ⟪h, w⟫_ℝ := rfl

@[simp, grind =]
theorem quadraticObj_zero_vec (H : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    quadraticObj H h 0 = 0 := by simp [quadraticObj_def]

@[simp, grind =]
theorem quadraticObj_zero_linear (H : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    quadraticObj H 0 w = (1 / 2) * ⟪w, H.toEuclideanLin w⟫_ℝ := by simp [quadraticObj_def]

/-- Gradient map `∇f(w) = H w + h` of `quadraticObj H h` for symmetric `H`. -/
def quadraticGrad (H : Matrix ι ι ℝ) (h w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  H.toEuclideanLin w + h

/-- Definitional unfolding of `quadraticGrad`. -/
theorem quadraticGrad_def (H : Matrix ι ι ℝ) (h w : EuclideanSpace ℝ ι) :
    quadraticGrad H h w = H.toEuclideanLin w + h := rfl

@[simp, grind =]
theorem quadraticGrad_zero_vec (H : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    quadraticGrad H h 0 = h := by simp [quadraticGrad_def]

@[simp, grind =]
theorem quadraticGrad_zero_linear (H : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    quadraticGrad H 0 w = H.toEuclideanLin w := by simp [quadraticGrad_def]

@[simp, grind =]
theorem quadraticGrad_ofLp (H : Matrix ι ι ℝ) (h w : EuclideanSpace ℝ ι) :
    (quadraticGrad H h w).ofLp = H *ᵥ w.ofLp + h.ofLp := rfl

/-- Fréchet gradient of `quadraticObj H h` at `w` when `H` is symmetric. -/
theorem hasGradientAt_quadraticObj {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (h w : EuclideanSpace ℝ ι) : HasGradientAt (quadraticObj H h) (quadraticGrad H h w) w := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := H.toEuclideanLin.toContinuousLinearMap
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w := hasFDerivAt_id w
  have hquad := (hid.inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪h, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) h) w :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) h).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hquad.add hlin).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    quadraticGrad_def, inner_add_left, L, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  have hsym := inner_toEuclideanLin_symm hH w v
  have hcomm : ⟪v, H.toEuclideanLin w⟫_ℝ = ⟪H.toEuclideanLin w, v⟫_ℝ :=
    real_inner_comm (H.toEuclideanLin w) v
  linarith

section LossOneNoDecidable

omit [DecidableEq ι]

/-- First quadratic loss component `L₁(w) = (1 / 2) * ⟪w, w⟫_ℝ`. -/
def lossOne (w : EuclideanSpace ℝ ι) : ℝ := (1 / 2) * ⟪w, w⟫_ℝ

/-- Definitional unfolding of `lossOne`. -/
theorem lossOne_def (w : EuclideanSpace ℝ ι) : lossOne w = (1 / 2) * ⟪w, w⟫_ℝ := rfl

@[simp, grind =]
theorem lossOne_zero : lossOne (0 : EuclideanSpace ℝ ι) = 0 := by simp [lossOne_def]

/-- Nonnegativity of `lossOne`. -/
theorem lossOne_nonneg (w : EuclideanSpace ℝ ι) : 0 ≤ lossOne w := by
  rw [lossOne_def]; exact mul_nonneg (by norm_num) real_inner_self_nonneg

end LossOneNoDecidable

/-- Expression of `lossOne` as `quadraticObj 1 0`. -/
theorem lossOne_eq_quadraticObj (w : EuclideanSpace ℝ ι) : lossOne w = quadraticObj 1 0 w := by
  rw [lossOne_def, quadraticObj_def, toEuclideanLin_one_apply, inner_zero_left, add_zero]

omit [DecidableEq ι] in
/-- Fréchet gradient of `lossOne` at `w` is `w`. -/
theorem hasGradientAt_lossOne (w : EuclideanSpace ℝ ι) : HasGradientAt lossOne w w := by
  classical
  have hfun : lossOne = quadraticObj (1 : Matrix ι ι ℝ) 0 := funext lossOne_eq_quadraticObj
  rw [hfun]; simpa only [quadraticGrad_zero_linear, toEuclideanLin_one_apply] using
    hasGradientAt_quadraticObj Matrix.isSymm_one 0 w

/-- Second quadratic loss component `L₂(w) = (1 / 2) * ⟪w, (Aᵀ * A) w⟫_ℝ`. -/
def lossTwo (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2) * ⟪w, (Aᵀ * A).toEuclideanLin w⟫_ℝ

/-- Definitional unfolding of `lossTwo`. -/
theorem lossTwo_def (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    lossTwo A w = (1 / 2) * ⟪w, (Aᵀ * A).toEuclideanLin w⟫_ℝ := rfl

@[simp, grind =]
theorem lossTwo_zero (A : Matrix ι ι ℝ) : lossTwo A 0 = 0 := by simp [lossTwo_def]

/-- Expression of `lossTwo A` as `quadraticObj (Aᵀ * A) 0`. -/
theorem lossTwo_eq_quadraticObj (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    lossTwo A w = quadraticObj (Aᵀ * A) 0 w := by
  rw [lossTwo_def, quadraticObj_def, inner_zero_left, add_zero]

/-- Nonnegativity of `lossTwo`. -/
theorem lossTwo_nonneg (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) : 0 ≤ lossTwo A w := by
  rw [lossTwo_def, inner_toEuclideanLin_eq_dotProduct]
  refine mul_nonneg (by norm_num) ?_
  simpa only [star_trivial] using (posSemidef_transpose_mul_self A).dotProduct_mulVec_nonneg w.ofLp

/-- Fréchet gradient of `lossTwo A` at `w` is `(Aᵀ * A).toEuclideanLin w`. -/
theorem hasGradientAt_lossTwo (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    HasGradientAt (lossTwo A) ((Aᵀ * A).toEuclideanLin w) w := by
  have hfun : lossTwo A = quadraticObj (Aᵀ * A) 0 := funext (lossTwo_eq_quadraticObj A)
  rw [hfun]; simpa only [quadraticGrad_zero_linear] using
    hasGradientAt_quadraticObj (isSymm_transpose_mul_self A) 0 w

/-- Composite quadratic loss `L(w) = L₁(w) + L₂(w)`. -/
def compositeQuadraticLoss (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  lossOne w + lossTwo A w

/-- Definitional unfolding of `compositeQuadraticLoss`. -/
theorem compositeQuadraticLoss_def (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    compositeQuadraticLoss A w = lossOne w + lossTwo A w := rfl

@[simp, grind =]
theorem compositeQuadraticLoss_zero (A : Matrix ι ι ℝ) :
    compositeQuadraticLoss A 0 = 0 := by simp [compositeQuadraticLoss_def]

/-- Compact form `L(w) = (1 / 2) * ⟪w, (1 + Aᵀ * A) w⟫_ℝ`. -/
theorem compositeQuadraticLoss_eq_half_inner_one_add (A : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) :
    compositeQuadraticLoss A w = (1 / 2) * ⟪w, (1 + Aᵀ * A).toEuclideanLin w⟫_ℝ := by
  rw [compositeQuadraticLoss_def, lossOne_def, lossTwo_def, toEuclideanLin_add_apply,
    toEuclideanLin_one_apply, inner_add_right]
  ring

/-- Expression of `compositeQuadraticLoss A` as `quadraticObj (1 + Aᵀ * A) 0`. -/
theorem compositeQuadraticLoss_eq_quadraticObj (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    compositeQuadraticLoss A w = quadraticObj (1 + Aᵀ * A) 0 w := by
  rw [compositeQuadraticLoss_eq_half_inner_one_add, quadraticObj_def, inner_zero_left, add_zero]

/-- Fréchet gradient of `compositeQuadraticLoss A` at `w` is `(1 + Aᵀ * A).toEuclideanLin w`. -/
theorem hasGradientAt_compositeQuadraticLoss (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    HasGradientAt (compositeQuadraticLoss A) ((1 + Aᵀ * A).toEuclideanLin w) w := by
  have hfun : compositeQuadraticLoss A = quadraticObj (1 + Aᵀ * A) 0 :=
    funext (compositeQuadraticLoss_eq_quadraticObj A)
  rw [hfun]; simpa only [quadraticGrad_zero_linear] using
    hasGradientAt_quadraticObj (Matrix.isSymm_one.add (isSymm_transpose_mul_self A)) 0 w

/-- Nonnegativity of `compositeQuadraticLoss`. -/
theorem compositeQuadraticLoss_nonneg (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    0 ≤ compositeQuadraticLoss A w := add_nonneg (lossOne_nonneg w) (lossTwo_nonneg A w)

/-- Unique global minimizer characterization `L(w) = 0 ↔ w = 0`. -/
theorem compositeQuadraticLoss_eq_zero_iff (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    compositeQuadraticLoss A w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ by rw [hw, compositeQuadraticLoss_zero]⟩
  rw [compositeQuadraticLoss_def] at h0
  have h1 : lossOne w = 0 := by linarith [lossOne_nonneg w, lossTwo_nonneg A w]
  rw [lossOne_def] at h1
  have hinner : ⟪w, w⟫_ℝ = 0 := by linarith
  exact inner_self_eq_zero.mp hinner

/-- Strict global minimality `L(0) < L(w)` for every `w ≠ 0`. -/
theorem compositeQuadraticLoss_strict_min (A : Matrix ι ι ℝ) {w : EuclideanSpace ℝ ι}
    (hw : w ≠ 0) : compositeQuadraticLoss A 0 < compositeQuadraticLoss A w := by
  rw [compositeQuadraticLoss_zero]
  exact lt_of_le_of_ne (compositeQuadraticLoss_nonneg A w)
    (fun h ↦ hw ((compositeQuadraticLoss_eq_zero_iff A w).mp h.symm))

end QuadraticObjectives

/-! ### Bounded Initialization -/

section BoundedInit

/-- Strict positivity of `λ_max(Aᵀ * A)` for every nonzero matrix `A`. -/
theorem maxEigenvalue_transpose_mul_self_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A ≠ 0) : 0 < (isSymm_transpose_mul_self A).maxEigenvalue := by
  classical
  have hex : ∃ i j : ι, A i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let v : ι → ℝ := Pi.single j₀ (1 : ℝ)
  have hquad : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ∑ k : ι, (A k j₀) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hmul : A *ᵥ v = fun k ↦ A k j₀ := by
      ext k; simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul]; simp [dotProduct, sq]
  have hle := (isSymm_transpose_mul_self A).dotProduct_mulVec_le_maxEigenvalue_mul v
  rw [hquad, (by simp [v, dotProduct, Pi.single_apply] : v ⬝ᵥ v = 1), mul_one] at hle
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hij)
    ((Finset.single_le_sum (fun k _ ↦ sq_nonneg (A k j₀)) (Finset.mem_univ i₀)).trans hle)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bounded initialization with explicit constants `C₁, C₂ > 0`: for every coordinate `i`,
`C₁ * λ_max(H) ≤ |[∇f(w₀)]_i| ≤ C₂ * λ_max(H)`. -/
def IsBoundedInitWith {H : Matrix ι ι ℝ} (hH : H.IsSymm) (h w₀ : EuclideanSpace ℝ ι)
    (C₁ C₂ : ℝ) : Prop :=
  0 < C₁ ∧ 0 < C₂ ∧ ∀ i : ι,
    C₁ * hH.maxEigenvalue ≤ |(quadraticGrad H h w₀).ofLp i| ∧
      |(quadraticGrad H h w₀).ofLp i| ≤ C₂ * hH.maxEigenvalue

/-- Existence of positive bounded-initialization constants `C₁, C₂ > 0` for
`f(w) = (1 / 2) * ⟪w, H w⟫_ℝ + ⟪h, w⟫_ℝ`. -/
def IsBoundedInit {H : Matrix ι ι ℝ} (hH : H.IsSymm) (h w₀ : EuclideanSpace ℝ ι) : Prop :=
  ∃ C₁ C₂ : ℝ, IsBoundedInitWith hH h w₀ C₁ C₂

/-- Definitional unfolding of `IsBoundedInitWith`. -/
theorem isBoundedInitWith_def {H : Matrix ι ι ℝ} (hH : H.IsSymm) (h w₀ : EuclideanSpace ℝ ι)
    (C₁ C₂ : ℝ) :
    IsBoundedInitWith hH h w₀ C₁ C₂ ↔
      0 < C₁ ∧ 0 < C₂ ∧ ∀ i : ι,
        C₁ * hH.maxEigenvalue ≤ |(quadraticGrad H h w₀).ofLp i| ∧
          |(quadraticGrad H h w₀).ofLp i| ≤ C₂ * hH.maxEigenvalue := Iff.rfl

/-- Definitional unfolding of `IsBoundedInit`. -/
theorem isBoundedInit_def {H : Matrix ι ι ℝ} (hH : H.IsSymm) (h w₀ : EuclideanSpace ℝ ι) :
    IsBoundedInit hH h w₀ ↔ ∃ C₁ C₂ : ℝ, IsBoundedInitWith hH h w₀ C₁ C₂ := Iff.rfl

/-- Witnessing `IsBoundedInit` from `IsBoundedInitWith`. -/
theorem IsBoundedInitWith.isBoundedInit {H : Matrix ι ι ℝ} {hH : H.IsSymm}
    {h w₀ : EuclideanSpace ℝ ι} {C₁ C₂ : ℝ} (hInit : IsBoundedInitWith hH h w₀ C₁ C₂) :
    IsBoundedInit hH h w₀ := ⟨C₁, C₂, hInit⟩

/-- Lower Loewner sandwich `(C₁ * λ_max(H)) • 1 ≤ absDiag (∇f(w₀))` from bounded initialization. -/
theorem IsBoundedInitWith.smul_one_le_absDiag {H : Matrix ι ι ℝ} {hH : H.IsSymm}
    {h w₀ : EuclideanSpace ℝ ι} {C₁ C₂ : ℝ} (hInit : IsBoundedInitWith hH h w₀ C₁ C₂) :
    (C₁ * hH.maxEigenvalue) • (1 : Matrix ι ι ℝ) ≤ absDiag (quadraticGrad H h w₀).ofLp :=
  Papers.arxiv_2510_06684.smul_one_le_absDiag fun i ↦ (hInit.2.2 i).1

/-- Upper Loewner sandwich `absDiag (∇f(w₀)) ≤ (C₂ * λ_max(H)) • 1` from bounded initialization. -/
theorem IsBoundedInitWith.absDiag_le_smul_one {H : Matrix ι ι ℝ} {hH : H.IsSymm}
    {h w₀ : EuclideanSpace ℝ ι} {C₁ C₂ : ℝ} (hInit : IsBoundedInitWith hH h w₀ C₁ C₂) :
    absDiag (quadraticGrad H h w₀).ofLp ≤ (C₂ * hH.maxEigenvalue) • (1 : Matrix ι ι ℝ) :=
  Papers.arxiv_2510_06684.absDiag_le_smul_one fun i ↦ (hInit.2.2 i).2

/-- Equivalence between `IsBoundedInitWith` and the two-sided Loewner sandwich on `absDiag`. -/
theorem isBoundedInitWith_iff_loewner {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (h w₀ : EuclideanSpace ℝ ι) (C₁ C₂ : ℝ) :
    IsBoundedInitWith hH h w₀ C₁ C₂ ↔
      0 < C₁ ∧ 0 < C₂ ∧
        (C₁ * hH.maxEigenvalue) • (1 : Matrix ι ι ℝ) ≤ absDiag (quadraticGrad H h w₀).ofLp ∧
        absDiag (quadraticGrad H h w₀).ofLp ≤ (C₂ * hH.maxEigenvalue) • (1 : Matrix ι ι ℝ) := by
  refine ⟨fun hInit ↦ ⟨hInit.1, hInit.2.1, hInit.smul_one_le_absDiag, hInit.absDiag_le_smul_one⟩,
    ?_⟩
  rintro ⟨hC₁, hC₂, hlo, hhi⟩
  rw [Matrix.le_iff, absDiag_def, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff] at hlo hhi
  exact ⟨hC₁, hC₂, fun i ↦ ⟨sub_nonneg.mp (hlo i), sub_nonneg.mp (hhi i)⟩⟩

/-- Nonvanishing of every initial gradient coordinate under bounded initialization when
`0 < λ_max(H)`. -/
theorem IsBoundedInitWith.grad_ofLp_ne_zero {H : Matrix ι ι ℝ} {hH : H.IsSymm}
    {h w₀ : EuclideanSpace ℝ ι} {C₁ C₂ : ℝ} (hInit : IsBoundedInitWith hH h w₀ C₁ C₂)
    (hmax : 0 < hH.maxEigenvalue) (i : ι) : (quadraticGrad H h w₀).ofLp i ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (mul_pos hInit.1 hmax) (hInit.2.2 i).1)

/-- Largest eigenvalue of the identity matrix on a nonempty index type is `1`. -/
@[simp]
theorem maxEigenvalue_one [Nonempty ι] : (Matrix.isSymm_one (n := ι)).maxEigenvalue = 1 := by
  refine le_antisymm ?_ ?_
  · refine Matrix.IsSymm.maxEigenvalue_le_of_forall_le_dotProduct Matrix.isSymm_one fun c ↦ ?_
    rw [Matrix.one_mulVec, one_mul]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let v : ι → ℝ := Pi.single i₀ (1 : ℝ)
    have hv : v ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 i₀; simp [v] at h1
    exact (Matrix.isSymm_one.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by rw [Matrix.one_mulVec, one_smul])).2

/-- Strict positivity of `λ_max(1 + Aᵀ * A)` on any nonempty index type. -/
theorem maxEigenvalue_one_add_transpose_mul_self_pos [Nonempty ι] (A : Matrix ι ι ℝ) :
    0 < (Matrix.isSymm_one.add (isSymm_transpose_mul_self A)).maxEigenvalue := by
  have hpd : (1 + Aᵀ * A).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_transpose_mul_self A)
  rw [isSymm_maxEigenvalue_congr _ hpd.isHermitian.isSymm rfl]; exact hpd.maxEigenvalue_pos

/-- Nonvanishing of every coordinate of `w₀` under bounded initialization for `L₁`. -/
theorem IsBoundedInitWith.ne_zero_of_one [Nonempty ι] {w₀ : EuclideanSpace ℝ ι} {C₁₁ C₁₂ : ℝ}
    (hInit₁ : IsBoundedInitWith Matrix.isSymm_one 0 w₀ C₁₁ C₁₂) (i : ι) : w₀.ofLp i ≠ 0 := by
  simpa only [quadraticGrad_zero_linear, toEuclideanLin_one_apply] using
    hInit₁.grad_ofLp_ne_zero (by rw [maxEigenvalue_one]; exact zero_lt_one) i

/-- Nonvanishing of every coordinate of `(Aᵀ * A) *ᵥ w₀.ofLp` under bounded initialization for
`L₂` when `A ≠ 0`. -/
theorem IsBoundedInitWith.ne_zero_of_transpose_mul_self {A : Matrix ι ι ℝ}
    (hA : A ≠ 0) {w₀ : EuclideanSpace ℝ ι} {C₂₁ C₂₂ : ℝ}
    (hInit₂ : IsBoundedInitWith (isSymm_transpose_mul_self A) 0 w₀ C₂₁ C₂₂) (i : ι) :
    ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0 := by
  simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using
    hInit₂.grad_ofLp_ne_zero (maxEigenvalue_transpose_mul_self_pos hA) i

end BoundedInit

/-! ### Spectral Contraction and Preconditioned Quadratic Operators -/

section SpectralContractionAndPrecond

section OptimalStepsize

variable {ι : Type*} [Fintype ι]

/-- Optimal spectral step size `η* = 2 / (λ_max(S) + λ_min(S))` for a symmetric matrix `S`. -/
def optimalSpectralStepsize {S : Matrix ι ι ℝ} (hS : S.IsSymm) : ℝ :=
  2 / (hS.maxEigenvalue + hS.minEigenvalue)

/-- Definitional unfolding of `optimalSpectralStepsize`. -/
theorem optimalSpectralStepsize_def {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    optimalSpectralStepsize hS = 2 / (hS.maxEigenvalue + hS.minEigenvalue) := rfl

/-- Positivity of `optimalSpectralStepsize` for positive-definite `S` on a nonempty index type. -/
theorem optimalSpectralStepsize_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS_pd : S.PosDef) :
    0 < optimalSpectralStepsize hS_pd.isHermitian.isSymm := by
  rw [optimalSpectralStepsize_def]
  exact div_pos two_pos (add_pos hS_pd.maxEigenvalue_pos hS_pd.isSymm_minEigenvalue_pos)

private lemma max_abs_one_sub_optimalSpectralStepsize_eq [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS_pd : S.PosDef) :
    let hS := hS_pd.isHermitian.isSymm
    let η := optimalSpectralStepsize hS
    max |1 - η * hS.minEigenvalue| |1 - η * hS.maxEigenvalue| =
      (hS_pd.spectralCond - 1) / (hS_pd.spectralCond + 1) := by
  intro hS η
  have hlmin_pos := hS_pd.isSymm_minEigenvalue_pos
  have hsum_pos := add_pos hS_pd.maxEigenvalue_pos hlmin_pos
  have h1 : 1 - η * hS.minEigenvalue =
      (hS.maxEigenvalue - hS.minEigenvalue) / (hS.maxEigenvalue + hS.minEigenvalue) := by
    dsimp [η]; rw [optimalSpectralStepsize_def]; field_simp [hsum_pos.ne']; ring
  have h2 : 1 - η * hS.maxEigenvalue =
      -((hS.maxEigenvalue - hS.minEigenvalue) / (hS.maxEigenvalue + hS.minEigenvalue)) := by
    dsimp [η]; rw [optimalSpectralStepsize_def]; field_simp [hsum_pos.ne']; ring
  rw [h1, h2, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hS.minEigenvalue_le_maxEigenvalue)
    hsum_pos.le), max_self, Matrix.PosDef.spectralCond_def]
  change (hS.maxEigenvalue - hS.minEigenvalue) / (hS.maxEigenvalue + hS.minEigenvalue) =
    (hS.maxEigenvalue / hS.minEigenvalue - 1) / (hS.maxEigenvalue / hS.minEigenvalue + 1)
  field_simp [hlmin_pos.ne']

end OptimalStepsize

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric operator contraction bound: for any symmetric matrix `S` on a finite index type and
any `η : ℝ`,
`‖(1 - η • S).toEuclideanLin y‖ ≤ max |1 - η * λ_min(S)| |1 - η * λ_max(S)| * ‖y‖`. -/
theorem norm_one_sub_smul_toEuclideanLin_le {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (η : ℝ) (y : EuclideanSpace ℝ ι) :
    ‖(1 - η • S).toEuclideanLin y‖ ≤
      max |1 - η * hS.minEigenvalue| |1 - η * hS.maxEigenvalue| * ‖y‖ := by
  refine (Matrix.norm_toEuclideanLin_le (1 - η • S) y).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
  by_cases hη : η = 0
  · subst hη; simp only [zero_smul, sub_zero, zero_mul, sub_zero, abs_one, max_self]
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  · let T : Matrix ι ι ℝ := 1 - η • S
    let hT : T.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hS.smul η))
    rw [hT.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    let μ : ℝ := hT.eigenvalues i; let v : ι → ℝ := ⇑(hT.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hnorm : ‖hT.eigenvectorBasis i‖ = 1 := hT.eigenvectorBasis.orthonormal.1 i
      have hb0 : hT.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      simp [hb0] at hnorm
    have heig_S : S *ᵥ v = (η⁻¹ * (1 - μ)) • v := by
      have h1 : v - η • (S *ᵥ v) = μ • v := by
        simpa only [T, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using
          hT.mulVec_eigenvectorBasis i
      have h2 : η • (S *ᵥ v) = (1 - μ) • v := by
        rw [sub_smul, one_smul]
        have hsub : v - μ • v = η • (S *ᵥ v) := by
          have := congrArg (fun u ↦ u + η • (S *ᵥ v) - μ • v) h1; simpa using this
        exact hsub.symm
      calc S *ᵥ v = (η⁻¹ * η) • (S *ᵥ v) := by rw [inv_mul_cancel₀ hη, one_smul]
        _ = η⁻¹ • ((1 - μ) • v) := by rw [mul_smul, h2]
        _ = (η⁻¹ * (1 - μ)) • v := (mul_smul _ _ _).symm
    have hmem := hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig_S
    have hμ_eq : μ = 1 - η * (η⁻¹ * (1 - μ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul, sub_sub_cancel]
    set lam : ℝ := η⁻¹ * (1 - μ)
    rcases le_or_gt 0 η with hη_nn | hη_neg
    · have hlo := mul_le_mul_of_nonneg_left hmem.1 hη_nn
      have hhi := mul_le_mul_of_nonneg_left hmem.2 hη_nn
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_le_neg (le_max_right |1 - η * hS.minEigenvalue| |1 - η * hS.maxEigenvalue|),
          neg_abs_le (1 - η * hS.maxEigenvalue)]
      · linarith [le_max_left |1 - η * hS.minEigenvalue| |1 - η * hS.maxEigenvalue|,
          le_abs_self (1 - η * hS.minEigenvalue)]
    · have hlo := mul_le_mul_of_nonpos_left hmem.2 hη_neg.le
      have hhi := mul_le_mul_of_nonpos_left hmem.1 hη_neg.le
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_le_neg (le_max_left |1 - η * hS.minEigenvalue| |1 - η * hS.maxEigenvalue|),
          neg_abs_le (1 - η * hS.minEigenvalue)]
      · linarith [le_max_right |1 - η * hS.minEigenvalue| |1 - η * hS.maxEigenvalue|,
          le_abs_self (1 - η * hS.maxEigenvalue)]

/-- Worst-case unit-vector lower bound for any step size `η : ℝ` on a positive-definite symmetric
matrix `S`: there exists `y` with `‖y‖ = 1` such that
`(κ₂(S) - 1) / (κ₂(S) + 1) ≤ ‖(1 - η • S).toEuclideanLin y‖`. -/
theorem exists_unit_norm_one_sub_smul_ge_cond_ratio [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS_pd : S.PosDef) (η : ℝ) :
    ∃ y : EuclideanSpace ℝ ι, ‖y‖ = 1 ∧
      (hS_pd.spectralCond - 1) / (hS_pd.spectralCond + 1) ≤
        ‖(1 - η • S).toEuclideanLin y‖ := by
  let hS := hS_pd.isHermitian.isSymm
  let lmin := hS.minEigenvalue; let lmax := hS.maxEigenvalue
  have hlmin_pos : 0 < lmin := hS_pd.isSymm_minEigenvalue_pos
  have hlmax_pos : 0 < lmax := hS_pd.maxEigenvalue_pos
  have hcond_eq : (hS_pd.spectralCond - 1) / (hS_pd.spectralCond + 1) =
      (lmax - lmin) / (lmax + lmin) := by
    rw [Matrix.PosDef.spectralCond_def]
    change (lmax / lmin - 1) / (lmax / lmin + 1) = (lmax - lmin) / (lmax + lmin)
    field_simp [hlmin_pos.ne']
  have hmax_ge : (lmax - lmin) / (lmax + lmin) ≤ max |1 - η * lmin| |1 - η * lmax| := by
    rw [div_le_iff₀ (add_pos hlmax_pos hlmin_pos)]
    have hid : lmax - lmin = lmax * (1 - η * lmin) - lmin * (1 - η * lmax) := by ring
    have h1 : lmax * (1 - η * lmin) ≤ lmax * max |1 - η * lmin| |1 - η * lmax| :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_left _ _)) hlmax_pos.le
    have h2 : -(lmin * (1 - η * lmax)) ≤ lmin * max |1 - η * lmin| |1 - η * lmax| := by
      have := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (le_max_right |1 - η * lmin| |1 - η * lmax|)) hlmin_pos.le
      linarith
    linarith
  have heig_norm : ∀ {μ : ℝ} {v : ι → ℝ}, v ⬝ᵥ v = 1 → S *ᵥ v = μ • v →
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = 1 ∧
        ‖(1 - η • S).toEuclideanLin (WithLp.toLp 2 v)‖ = |1 - η * μ| := by
    intro μ v hv1 heig
    have hy_norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by
        rw [norm_sq_eq_dotProduct, hv1]
      nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ ι)]
    have hact : (1 - η • S).toEuclideanLin (WithLp.toLp 2 v) =
        (1 - η * μ) • (WithLp.toLp 2 v) := by
      apply WithLp.ofLp_injective 2
      rw [toEuclideanLin_ofLp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig,
        smul_smul, WithLp.ofLp_smul, sub_smul, one_smul]
    exact ⟨hy_norm, by rw [hact, norm_smul, Real.norm_eq_abs, hy_norm, mul_one]⟩
  obtain ⟨vmin, hvmin1, heig_min⟩ := hS.exists_unit_eigenvector_minEigenvalue
  obtain ⟨vmax, hvmax1, heig_max⟩ := hS.exists_unit_eigenvector_maxEigenvalue
  obtain ⟨hymin1, hymin_act⟩ := heig_norm hvmin1 heig_min
  obtain ⟨hymax1, hymax_act⟩ := heig_norm hvmax1 heig_max
  rcases le_total |1 - η * lmax| |1 - η * lmin| with hle | hle
  · refine ⟨WithLp.toLp 2 vmin, hymin1, ?_⟩
    rw [hcond_eq, hymin_act]; exact hmax_ge.trans (max_eq_left hle).le
  · refine ⟨WithLp.toLp 2 vmax, hymax1, ?_⟩
    rw [hcond_eq, hymax_act]; exact hmax_ge.trans (max_eq_right hle).le

/-- Optimal one-step spectral contraction bound at `optimalSpectralStepsize`. -/
theorem norm_one_sub_optimalSpectralStepsize_toEuclideanLin_le [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS_pd : S.PosDef) (y : EuclideanSpace ℝ ι) :
    ‖(1 - optimalSpectralStepsize hS_pd.isHermitian.isSymm • S).toEuclideanLin y‖ ≤
      ((hS_pd.spectralCond - 1) / (hS_pd.spectralCond + 1)) * ‖y‖ := by
  have h := norm_one_sub_smul_toEuclideanLin_le hS_pd.isHermitian.isSymm
    (optimalSpectralStepsize hS_pd.isHermitian.isSymm) y
  rwa [max_abs_one_sub_optimalSpectralStepsize_eq hS_pd] at h

/-- Sharp attainment of `(κ₂(S) - 1) / (κ₂(S) + 1)` at `optimalSpectralStepsize`. -/
theorem exists_unit_norm_one_sub_optimalSpectralStepsize_eq [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS_pd : S.PosDef) :
    ∃ y : EuclideanSpace ℝ ι, ‖y‖ = 1 ∧
      ‖(1 - optimalSpectralStepsize hS_pd.isHermitian.isSymm • S).toEuclideanLin y‖ =
        (hS_pd.spectralCond - 1) / (hS_pd.spectralCond + 1) := by
  obtain ⟨y, hy1, hge⟩ := exists_unit_norm_one_sub_smul_ge_cond_ratio hS_pd
    (optimalSpectralStepsize hS_pd.isHermitian.isSymm)
  have hle := norm_one_sub_optimalSpectralStepsize_toEuclideanLin_le hS_pd y
  rw [hy1, mul_one] at hle; exact ⟨y, hy1, le_antisymm hle hge⟩

/-- AutoAdam weighted-norm matrix `W = D₂⁰ (D₁⁰)⁻¹ + Aᵀ A` on the composite quadratic loss. -/
def autoAdamWeightMatrix (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  absDiag ((Aᵀ * A) *ᵥ w₀.ofLp) * (absDiag w₀.ofLp)⁻¹ + Aᵀ * A

/-- Definitional unfolding of `autoAdamWeightMatrix`. -/
theorem autoAdamWeightMatrix_def (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) :
    autoAdamWeightMatrix A w₀ =
      absDiag ((Aᵀ * A) *ᵥ w₀.ofLp) * (absDiag w₀.ofLp)⁻¹ + Aᵀ * A := rfl

/-- AutoAdam effective preconditioned matrix `M_AutoAdam = (D₁⁰)⁻¹ + (D₂⁰)⁻¹ Aᵀ A`. -/
def autoAdamPrecondMatrix (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (absDiag w₀.ofLp)⁻¹ + (absDiag ((Aᵀ * A) *ᵥ w₀.ofLp))⁻¹ * (Aᵀ * A)

/-- Definitional unfolding of `autoAdamPrecondMatrix`. -/
theorem autoAdamPrecondMatrix_def (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) :
    autoAdamPrecondMatrix A w₀ =
      (absDiag w₀.ofLp)⁻¹ + (absDiag ((Aᵀ * A) *ᵥ w₀.ofLp))⁻¹ * (Aᵀ * A) := rfl

/-- AutoAdam symmetrized preconditioned matrix `(D₁⁰)⁻¹ + (D₂⁰)⁻¹/² Aᵀ A (D₂⁰)⁻¹/²`. -/
def autoAdamSymmPrecond (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (absDiag w₀.ofLp)⁻¹ +
    invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) * (Aᵀ * A) * invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp)

/-- Definitional unfolding of `autoAdamSymmPrecond`. -/
theorem autoAdamSymmPrecond_def (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) :
    autoAdamSymmPrecond A w₀ =
      (absDiag w₀.ofLp)⁻¹ +
        invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) * (Aᵀ * A) *
          invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) := rfl

/-- Adam weighted-norm matrix `W_Adam = 1 + Aᵀ A` on the composite quadratic loss. -/
def adamWeightMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 + Aᵀ * A

/-- Definitional unfolding of `adamWeightMatrix`. -/
theorem adamWeightMatrix_def (A : Matrix ι ι ℝ) : adamWeightMatrix A = 1 + Aᵀ * A := rfl

@[simp, grind =]
theorem adamWeightMatrix_zero : adamWeightMatrix (0 : Matrix ι ι ℝ) = 1 := by
  simp [adamWeightMatrix_def]

/-- Adam effective preconditioned matrix `M_Adam = (D⁰)⁻¹ (1 + Aᵀ A)`. -/
def adamPrecondMatrix (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (absDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp))⁻¹ * (1 + Aᵀ * A)

/-- Definitional unfolding of `adamPrecondMatrix`. -/
theorem adamPrecondMatrix_def (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) :
    adamPrecondMatrix A w₀ = (absDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp))⁻¹ * (1 + Aᵀ * A) := rfl

/-- Adam symmetrized preconditioned matrix `(D⁰)⁻¹/² (1 + Aᵀ A) (D⁰)⁻¹/²`. -/
def adamSymmPrecond (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) * (1 + Aᵀ * A) *
    invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp)

/-- Definitional unfolding of `adamSymmPrecond`. -/
theorem adamSymmPrecond_def (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι) :
    adamSymmPrecond A w₀ =
      invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) * (1 + Aᵀ * A) *
        invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) := rfl

/-- Positive definiteness of `autoAdamWeightMatrix A w₀` under nonvanishing initial gradients. -/
theorem autoAdamWeightMatrix_posDef {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv₁ : ∀ i, w₀.ofLp i ≠ 0) (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    (autoAdamWeightMatrix A w₀).PosDef := by
  rw [autoAdamWeightMatrix_def]
  exact (absDiag_mul_inv_posDef hv₁ hv₂).add_posSemidef (posSemidef_transpose_mul_self A)

/-- Positive definiteness of `autoAdamSymmPrecond A w₀` under nonvanishing initial gradient `w₀`. -/
theorem autoAdamSymmPrecond_posDef {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv₁ : ∀ i, w₀.ofLp i ≠ 0) : (autoAdamSymmPrecond A w₀).PosDef := by
  rw [autoAdamSymmPrecond_def]
  have hconj : invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) * (Aᵀ * A) *
      invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) =
      (invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp))ᴴ * (Aᵀ * A) *
        invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      (invSqrtAbsDiag_isSymm ((Aᵀ * A) *ᵥ w₀.ofLp)).eq]
  exact (absDiag_posDef_of_ne_zero hv₁).inv.add_posSemidef
    (hconj ▸ (posSemidef_transpose_mul_self A).conjTranspose_mul_mul_same _)

/-- Positive definiteness of `adamWeightMatrix A`. -/
theorem adamWeightMatrix_posDef (A : Matrix ι ι ℝ) : (adamWeightMatrix A).PosDef := by
  rw [adamWeightMatrix_def]
  exact Matrix.PosDef.one.add_posSemidef (posSemidef_transpose_mul_self A)

/-- Positive definiteness of `adamSymmPrecond A w₀` under nonvanishing initial gradient. -/
theorem adamSymmPrecond_posDef {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) : (adamSymmPrecond A w₀).PosDef := by
  rw [adamSymmPrecond_def]
  have hconj : invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) * (1 + Aᵀ * A) *
      invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) =
      (invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp))ᴴ * (1 + Aᵀ * A) *
        invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      (invSqrtAbsDiag_isSymm ((1 + Aᵀ * A) *ᵥ w₀.ofLp)).eq]
  rw [hconj]
  exact (adamWeightMatrix_posDef A).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_invSqrtAbsDiag_of_ne_zero hv))

/-- Additive decomposition `(D⁰)⁻¹/² (1 + Aᵀ A) (D⁰)⁻¹/² = (D⁰)⁻¹ + (D⁰)⁻¹/² Aᵀ A (D⁰)⁻¹/²`. -/
theorem adamSymmPrecond_eq_add {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    adamSymmPrecond A w₀ =
      (absDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp))⁻¹ +
        invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) * (Aᵀ * A) *
          invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp) := by
  rw [adamSymmPrecond_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    invSqrtAbsDiag_mul_invSqrtAbsDiag hv]

/-- Factorization `M_AutoAdam = (D₂⁰)⁻¹ * W` of the AutoAdam preconditioned matrix. -/
theorem autoAdamPrecondMatrix_eq_inv_mul_weight {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    autoAdamPrecondMatrix A w₀ =
      (absDiag ((Aᵀ * A) *ᵥ w₀.ofLp))⁻¹ * autoAdamWeightMatrix A w₀ := by
  have hdet : IsUnit (absDiag ((Aᵀ * A) *ᵥ w₀.ofLp)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_absDiag_of_ne_zero hv₂)
  rw [autoAdamPrecondMatrix_def, autoAdamWeightMatrix_def, Matrix.mul_add]
  congr 1; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Symmetric congruence `(D₂⁰)⁻¹/² * W * (D₂⁰)⁻¹/² = M_sym`. -/
theorem autoAdamSymmPrecond_eq_invSqrt_mul_weight_mul_invSqrt {A : Matrix ι ι ℝ}
    {w₀ : EuclideanSpace ℝ ι} (hv₁ : ∀ i, w₀.ofLp i ≠ 0)
    (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) * autoAdamWeightMatrix A w₀ *
        invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) =
      autoAdamSymmPrecond A w₀ := by
  rw [autoAdamWeightMatrix_def, autoAdamSymmPrecond_def, Matrix.mul_add, Matrix.add_mul,
    invSqrtAbsDiag_mul_absDiag_mul_inv_mul_invSqrtAbsDiag hv₁ hv₂]

/-- Condition-number equality `κ₂(√W * (D₂⁰)⁻¹ * √W) = κ₂(M_sym)` under similarity conjugation. -/
theorem autoAdam_sqrtWeight_cond_eq {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv₁ : ∀ i, w₀.ofLp i ≠ 0) (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    let hW : (autoAdamWeightMatrix A w₀).PosDef := autoAdamWeightMatrix_posDef hv₁ hv₂
    let sqrtW := CFC.sqrt (autoAdamWeightMatrix A w₀)
    let L := sqrtW * invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp)
    have hL : IsUnit L := (hW.isStrictlyPositive.isUnit_cfcSqrt _).mul
      (isUnit_invSqrtAbsDiag_of_ne_zero hv₂)
    (Matrix.posDef_self_mul_transpose_of_isUnit hL).spectralCond =
      (autoAdamSymmPrecond_posDef (A := A) hv₁).spectralCond := by
  intro hW sqrtW L hL
  have hsqrt_t : sqrtWᵀ = sqrtW := by
    dsimp [sqrtW]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
  have hLtL : Lᵀ * L = autoAdamSymmPrecond A w₀ := by
    dsimp [L]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc sqrtWᵀ, hsqrt_t,
      CFC.sqrt_mul_sqrt_self _ hW.posSemidef.nonneg, (invSqrtAbsDiag_isSymm _).eq,
      ← Matrix.mul_assoc]
    exact autoAdamSymmPrecond_eq_invSqrt_mul_weight_mul_invSqrt hv₁ hv₂
  rw [Matrix.PosDef.spectralCond_mul_transpose_self_eq hL]; exact posDef_spectralCond_congr _ _ hLtL

/-- Condition number equality `κ₂(√W_Adam * (D⁰)⁻¹ * √W_Adam) = κ₂(M_Adam_sym)` for Adam. -/
theorem adam_sqrtWeight_cond_eq {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι}
    (hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    let hW : (adamWeightMatrix A).PosDef := adamWeightMatrix_posDef A
    let sqrtW := CFC.sqrt (adamWeightMatrix A)
    let L := sqrtW * invSqrtAbsDiag ((1 + Aᵀ * A) *ᵥ w₀.ofLp)
    have hL : IsUnit L := (hW.isStrictlyPositive.isUnit_cfcSqrt _).mul
      (isUnit_invSqrtAbsDiag_of_ne_zero hv)
    (Matrix.posDef_self_mul_transpose_of_isUnit hL).spectralCond =
      (adamSymmPrecond_posDef hv).spectralCond := by
  intro hW sqrtW L hL
  have hsqrt_t : sqrtWᵀ = sqrtW := by
    dsimp [sqrtW]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
  have hLtL : Lᵀ * L = adamSymmPrecond A w₀ := by
    dsimp [L]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc sqrtWᵀ, hsqrt_t,
      CFC.sqrt_mul_sqrt_self _ hW.posSemidef.nonneg, (invSqrtAbsDiag_isSymm _).eq,
      ← Matrix.mul_assoc, adamWeightMatrix_def, adamSymmPrecond_def]
  rw [Matrix.PosDef.spectralCond_mul_transpose_self_eq hL]; exact posDef_spectralCond_congr _ _ hLtL

private lemma weightedNorm_one_sub_optimalSpectralStepsize_mul_le [Nonempty ι]
    {W R M M_sym : Matrix ι ι ℝ} (hW : W.PosDef) (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (hM_eq : M = (R * R) * W) (hMsym_eq : M_sym = R * W * R) (hMsym_pd : M_sym.PosDef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm W
        ((1 - optimalSpectralStepsize hMsym_pd.isHermitian.isSymm • M).toEuclideanLin x) ≤
      ((hMsym_pd.spectralCond - 1) / (hMsym_pd.spectralCond + 1)) *
        Matrix.weightedNorm W x := by
  let sqrtW := CFC.sqrt W; let L := sqrtW * R
  have hsqrt_t : sqrtWᵀ = sqrtW := by
    dsimp [sqrtW]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian.eq
  have hsqrt_sq : sqrtW * sqrtW = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hsqrt_gram : sqrtWᵀ * sqrtW = W := by rw [hsqrt_t, hsqrt_sq]
  have hL : IsUnit L := (hW.isStrictlyPositive.isUnit_cfcSqrt W).mul hR_unit
  let hLLt_pd : (L * Lᵀ).PosDef := Matrix.posDef_self_mul_transpose_of_isUnit hL
  let hLtL_pd : (Lᵀ * L).PosDef := Matrix.posDef_transpose_mul_self_of_isUnit hL
  have hLtL_eq : Lᵀ * L = M_sym := by
    dsimp [L]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc sqrtWᵀ, hsqrt_t,
      hsqrt_sq, hR_symm.eq, ← Matrix.mul_assoc, hMsym_eq]
  have hLLt_eq : L * Lᵀ = sqrtW * (R * R) * sqrtW := by
    dsimp [L]; rw [Matrix.transpose_mul, hR_symm.eq, hsqrt_t]; simp only [Matrix.mul_assoc]
  have hstep_eq : optimalSpectralStepsize hMsym_pd.isHermitian.isSymm =
      optimalSpectralStepsize hLLt_pd.isHermitian.isSymm := by
    rw [optimalSpectralStepsize_def, optimalSpectralStepsize_def,
      Matrix.maxEigenvalue_mul_transpose_self_eq L hLLt_pd.isHermitian.isSymm
        hLtL_pd.isHermitian.isSymm,
      Matrix.minEigenvalue_mul_transpose_self_eq_of_isUnit hL,
      isSymm_maxEigenvalue_congr _ hMsym_pd.isHermitian.isSymm hLtL_eq,
      isSymm_minEigenvalue_congr _ hMsym_pd.isHermitian.isSymm hLtL_eq]
  have hcond_eq : hLLt_pd.spectralCond = hMsym_pd.spectralCond := by
    rw [Matrix.PosDef.spectralCond_mul_transpose_self_eq hL]
    exact posDef_spectralCond_congr hLtL_pd hMsym_pd hLtL_eq
  let s := optimalSpectralStepsize hLLt_pd.isHermitian.isSymm
  have hintertwine : sqrtW * (1 - s • M) = (1 - s • (L * Lᵀ)) * sqrtW := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hM_eq, hLLt_eq, ← hsqrt_sq]; simp only [Matrix.mul_assoc]
  rw [hstep_eq, Matrix.weightedNorm_eq_norm_toEuclideanLin hsqrt_gram,
    Matrix.weightedNorm_eq_norm_toEuclideanLin hsqrt_gram, ← toEuclideanLin_mul_apply,
    hintertwine, toEuclideanLin_mul_apply]
  exact (norm_one_sub_optimalSpectralStepsize_toEuclideanLin_le hLLt_pd
    (sqrtW.toEuclideanLin x)).trans_eq (by rw [hcond_eq])

/-- Linear-iteration reduction of `noBiasAutoAdamRollout` with `n = 2`, `β₁ = 0`, `β₂ = 1` on the
composite quadratic objective `L₁ + L₂`. -/
theorem noBiasAutoAdamRollout_quadratic_succ (η : ℝ) (A : Matrix ι ι ℝ)
    (w₀ : EuclideanSpace ℝ ι) (hv₁ : ∀ i, w₀.ofLp i ≠ 0)
    (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) (t : ℕ) :
    (noBiasAutoAdamRollout 2 0 1 η
        ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ (t + 1)).params =
      (1 - (η / 2) • autoAdamPrecondMatrix A w₀).toEuclideanLin
        (noBiasAutoAdamRollout 2 0 1 η
          ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ t).params := by
  have hv₁' : ∀ i, (quadraticGrad 1 0 w₀).ofLp i ≠ 0 := fun i ↦ by
    simpa only [quadraticGrad_zero_linear, toEuclideanLin_one_apply] using hv₁ i
  have hv₂' : ∀ i, (quadraticGrad (Aᵀ * A) 0 w₀).ofLp i ≠ 0 := fun i ↦ by
    simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using hv₂ i
  rw [noBiasAutoAdamRollout_zero_one_params_succ_two η
    (quadraticGrad 1 0) (quadraticGrad (Aᵀ * A) 0) w₀ hv₁' hv₂' t]
  have hg₁ : (quadraticGrad 1 0 w₀).ofLp = w₀.ofLp := by
    rw [quadraticGrad_zero_linear, toEuclideanLin_one_apply]
  have hg₂ : (quadraticGrad (Aᵀ * A) 0 w₀).ofLp = (Aᵀ * A) *ᵥ w₀.ofLp := by
    rw [quadraticGrad_zero_linear, toEuclideanLin_ofLp]
  rw [hg₁, hg₂, quadraticGrad_zero_linear, quadraticGrad_zero_linear, toEuclideanLin_one_apply,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_add_apply, ← autoAdamPrecondMatrix_def,
    toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply]

/-- Linear-iteration reduction of `noBiasAdamRollout` with `β₁ = 0`, `β₂ = 1` on the composite
quadratic objective `L`. -/
theorem noBiasAdamRollout_quadratic_succ (η : ℝ) (A : Matrix ι ι ℝ)
    (w₀ : EuclideanSpace ℝ ι) (hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) (t : ℕ) :
    (noBiasAdamRollout 0 1 η (quadraticGrad (1 + Aᵀ * A) 0) w₀ (t + 1)).params =
      (1 - η • adamPrecondMatrix A w₀).toEuclideanLin
        (noBiasAdamRollout 0 1 η (quadraticGrad (1 + Aᵀ * A) 0) w₀ t).params := by
  have hv' : ∀ i, (quadraticGrad (1 + Aᵀ * A) 0 w₀).ofLp i ≠ 0 := fun i ↦ by
    simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using hv i
  rw [noBiasAdamRollout_zero_one_params_succ η (quadraticGrad (1 + Aᵀ * A) 0) w₀ hv' t]
  have hg : (quadraticGrad (1 + Aᵀ * A) 0 w₀).ofLp = (1 + Aᵀ * A) *ᵥ w₀.ofLp := by
    rw [quadraticGrad_zero_linear, toEuclideanLin_ofLp]
  rw [hg, quadraticGrad_zero_linear, ← toEuclideanLin_mul_apply, ← adamPrecondMatrix_def,
    toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply]

end SpectralContractionAndPrecond

/-! ### Theorem 1: Convergence of AutoAdam and Adam in Weighted and Euclidean Norms -/

section LinearConv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear convergence of an iterate sequence `w` in both the `W`-weighted norm and the Euclidean
norm with contraction factor `ρ`. -/
def IsWeightedLinearlyConvergent {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (w : ℕ → EuclideanSpace ℝ ι) (ρ : ℝ) : Prop :=
  (∀ t, Matrix.weightedNorm W (w (t + 1)) ≤ ρ * Matrix.weightedNorm W (w t)) ∧
  (∀ t, Matrix.weightedNorm W (w (t + 1)) / Matrix.weightedNorm W (w t) ≤ ρ) ∧
  (∀ t, Matrix.weightedNorm W (w t) ≤ ρ ^ t * Matrix.weightedNorm W (w 0)) ∧
  (∀ t, ‖w t‖ ≤ Real.sqrt hW.spectralCond * ρ ^ t * ‖w 0‖) ∧
  Filter.Tendsto (fun t ↦ ‖w t‖) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsWeightedLinearlyConvergent`. -/
theorem isWeightedLinearlyConvergent_def {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (w : ℕ → EuclideanSpace ℝ ι) (ρ : ℝ) :
    IsWeightedLinearlyConvergent hW w ρ ↔
      (∀ t, Matrix.weightedNorm W (w (t + 1)) ≤ ρ * Matrix.weightedNorm W (w t)) ∧
      (∀ t, Matrix.weightedNorm W (w (t + 1)) / Matrix.weightedNorm W (w t) ≤ ρ) ∧
      (∀ t, Matrix.weightedNorm W (w t) ≤ ρ ^ t * Matrix.weightedNorm W (w 0)) ∧
      (∀ t, ‖w t‖ ≤ Real.sqrt hW.spectralCond * ρ ^ t * ‖w 0‖) ∧
      Filter.Tendsto (fun t ↦ ‖w t‖) Filter.atTop (nhds 0) := Iff.rfl

end LinearConv

section MainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma linear_convergence_of_weightedNorm_step {W : Matrix ι ι ℝ} (hW : W.PosDef)
    {w : ℕ → EuclideanSpace ℝ ι} {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hstep : ∀ t, Matrix.weightedNorm W (w (t + 1)) ≤ ρ * Matrix.weightedNorm W (w t)) :
    IsWeightedLinearlyConvergent hW w ρ := by
  have hdiv : ∀ t, Matrix.weightedNorm W (w (t + 1)) / Matrix.weightedNorm W (w t) ≤ ρ := fun t ↦ by
    rcases eq_or_lt_of_le (Matrix.weightedNorm_nonneg W (w t)) with h0 | hpos
    · rw [← h0, div_zero]; exact hρ_nn
    · exact (div_le_iff₀ hpos).mpr (hstep t)
  have hgeom : ∀ t, Matrix.weightedNorm W (w t) ≤ ρ ^ t * Matrix.weightedNorm W (w 0) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
        calc Matrix.weightedNorm W (w (t + 1)) ≤ ρ * Matrix.weightedNorm W (w t) := hstep t
          _ ≤ ρ * (ρ ^ t * Matrix.weightedNorm W (w 0)) := mul_le_mul_of_nonneg_left ih hρ_nn
          _ = ρ ^ (t + 1) * Matrix.weightedNorm W (w 0) := by ring
  let hW_sym := hW.isHermitian.isSymm
  have hlmin_pos := hW.isSymm_minEigenvalue_pos; have hlmax_nn := hW.maxEigenvalue_pos.le
  have hsqrt_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun ha hb hsq ↦ by
    simpa only [Real.sqrt_sq ha, Real.sqrt_sq hb] using Real.sqrt_le_sqrt hsq
  have hlower : ∀ x : EuclideanSpace ℝ ι,
      Real.sqrt hW_sym.minEigenvalue * ‖x‖ ≤ Matrix.weightedNorm W x := fun x ↦
    hsqrt_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) (Matrix.weightedNorm_nonneg W x) (by
      rw [mul_pow, Real.sq_sqrt hlmin_pos.le, Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef,
        inner_toEuclideanLin_eq_dotProduct, norm_sq_eq_dotProduct]
      exact hW_sym.minEigenvalue_mul_dotProduct_le x.ofLp)
  have hupper : ∀ x : EuclideanSpace ℝ ι,
      Matrix.weightedNorm W x ≤ Real.sqrt hW_sym.maxEigenvalue * ‖x‖ := fun x ↦
    hsqrt_le (Matrix.weightedNorm_nonneg W x) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) (by
      rw [mul_pow, Real.sq_sqrt hlmax_nn, Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef,
        inner_toEuclideanLin_eq_dotProduct, norm_sq_eq_dotProduct]
      exact hW_sym.dotProduct_mulVec_le_maxEigenvalue_mul x.ofLp)
  have heuclid : ∀ t, ‖w t‖ ≤ Real.sqrt hW.spectralCond * ρ ^ t * ‖w 0‖ := fun t ↦ by
    have h1 := (hlower (w t)).trans ((hgeom t).trans
      (mul_le_mul_of_nonneg_left (hupper (w 0)) (pow_nonneg hρ_nn t)))
    rw [Matrix.PosDef.spectralCond_def, Real.sqrt_div hlmax_nn]
    exact ((le_div_iff₀' (Real.sqrt_pos.mpr hlmin_pos)).mpr h1).trans_eq (by ring)
  exact ⟨hstep, hdiv, hgeom, heuclid, squeeze_zero (fun t ↦ norm_nonneg (w t)) heuclid (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul
      (Real.sqrt hW.spectralCond)).mul_const ‖w 0‖)⟩

/-- Linear convergence of `AutoAdam` without bias correction (`β₁ = 0`, `β₂ = 1`) on the
composite quadratic loss in both `W`-weighted and Euclidean norms. -/
theorem theorem_main_result_autoAdam (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι)
    (hv₁ : ∀ i, w₀.ofLp i ≠ 0) (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    let hW : (autoAdamWeightMatrix A w₀).PosDef := autoAdamWeightMatrix_posDef hv₁ hv₂
    let hM : (autoAdamSymmPrecond A w₀).PosDef := autoAdamSymmPrecond_posDef hv₁
    ∃ η > 0, IsWeightedLinearlyConvergent hW
      (fun t ↦ (noBiasAutoAdamRollout 2 0 1 η
        ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ t).params)
      ((hM.spectralCond - 1) / (hM.spectralCond + 1)) := by
  intro hW hM
  let η : ℝ := 2 * optimalSpectralStepsize hM.isHermitian.isSymm
  refine ⟨η, mul_pos two_pos (optimalSpectralStepsize_pos hM), ?_⟩
  have hcond_ge := hM.one_le_spectralCond
  refine linear_convergence_of_weightedNorm_step hW
    (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) ?_
  intro t
  have hhalf : η / 2 = optimalSpectralStepsize hM.isHermitian.isSymm := by dsimp [η]; ring
  rw [noBiasAutoAdamRollout_quadratic_succ η A w₀ hv₁ hv₂ t, hhalf]
  exact weightedNorm_one_sub_optimalSpectralStepsize_mul_le hW (invSqrtAbsDiag_isSymm _)
    (isUnit_invSqrtAbsDiag_of_ne_zero hv₂)
    ((invSqrtAbsDiag_mul_invSqrtAbsDiag hv₂).symm ▸ autoAdamPrecondMatrix_eq_inv_mul_weight hv₂)
    (autoAdamSymmPrecond_eq_invSqrt_mul_weight_mul_invSqrt hv₁ hv₂).symm hM _

/-- Linear convergence of `Adam` without bias correction (`β₁ = 0`, `β₂ = 1`) on the composite
quadratic loss in both `W_Adam`-weighted and Euclidean norms. -/
theorem theorem_main_result_adam (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι)
    (hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    let hW : (adamWeightMatrix A).PosDef := adamWeightMatrix_posDef A
    let hM : (adamSymmPrecond A w₀).PosDef := adamSymmPrecond_posDef hv
    ∃ η > 0, IsWeightedLinearlyConvergent hW
      (fun t ↦ (noBiasAdamRollout 0 1 η (quadraticGrad (1 + Aᵀ * A) 0) w₀ t).params)
      ((hM.spectralCond - 1) / (hM.spectralCond + 1)) := by
  intro hW hM
  let η : ℝ := optimalSpectralStepsize hM.isHermitian.isSymm
  refine ⟨η, optimalSpectralStepsize_pos hM, ?_⟩
  have hcond_ge := hM.one_le_spectralCond
  refine linear_convergence_of_weightedNorm_step hW
    (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) ?_
  intro t
  rw [noBiasAdamRollout_quadratic_succ η A w₀ hv t]
  exact weightedNorm_one_sub_optimalSpectralStepsize_mul_le hW (invSqrtAbsDiag_isSymm _)
    (isUnit_invSqrtAbsDiag_of_ne_zero hv)
    (by rw [invSqrtAbsDiag_mul_invSqrtAbsDiag hv, adamPrecondMatrix_def, adamWeightMatrix_def])
    (adamSymmPrecond_def A w₀) hM _

/-- Combined linear convergence guarantee for both `AutoAdam` and `Adam` without bias correction
(`β₁ = 0`, `β₂ = 1`) on `L(w) = ½ wᵀ w + ½ wᵀ Aᵀ A w`. -/
theorem theorem_main_result (A : Matrix ι ι ℝ) (w₀ : EuclideanSpace ℝ ι)
    (hv₁ : ∀ i, w₀.ofLp i ≠ 0) (hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0)
    (hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) :
    (let hW : (autoAdamWeightMatrix A w₀).PosDef := autoAdamWeightMatrix_posDef hv₁ hv₂
     let hM : (autoAdamSymmPrecond A w₀).PosDef := autoAdamSymmPrecond_posDef hv₁
     ∃ η > 0, IsWeightedLinearlyConvergent hW
       (fun t ↦ (noBiasAutoAdamRollout 2 0 1 η
         ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ t).params)
       ((hM.spectralCond - 1) / (hM.spectralCond + 1))) ∧
    (let hW : (adamWeightMatrix A).PosDef := adamWeightMatrix_posDef A
     let hM : (adamSymmPrecond A w₀).PosDef := adamSymmPrecond_posDef hv
     ∃ η > 0, IsWeightedLinearlyConvergent hW
       (fun t ↦ (noBiasAdamRollout 0 1 η (quadraticGrad (1 + Aᵀ * A) 0) w₀ t).params)
       ((hM.spectralCond - 1) / (hM.spectralCond + 1))) :=
  ⟨theorem_main_result_autoAdam A w₀ hv₁ hv₂, theorem_main_result_adam A w₀ hv⟩

end MainTheorem

/-! ### Corollary 1.1: Condition-Number Bounds, Sharp Repair, and Counterexample -/

section CorollaryCondNum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma cond_ratio_mono {κ₁ κ₂ : ℝ} (h₁ : -1 < κ₁) (hle : κ₁ ≤ κ₂) :
    (κ₁ - 1) / (κ₁ + 1) ≤ (κ₂ - 1) / (κ₂ + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma linear_convergence_of_cond_le {W : Matrix ι ι ℝ} (hW : W.PosDef)
    {w : ℕ → EuclideanSpace ℝ ι} {κ₁ κ₂ : ℝ} (hκ₁ : 1 ≤ κ₁) (hκ : κ₁ ≤ κ₂)
    (hstep : ∀ t, Matrix.weightedNorm W (w (t + 1)) ≤
      ((κ₁ - 1) / (κ₁ + 1)) * Matrix.weightedNorm W (w t)) :
    IsWeightedLinearlyConvergent hW w ((κ₂ - 1) / (κ₂ + 1)) := by
  have hκ₂ : 1 ≤ κ₂ := hκ₁.trans hκ
  exact linear_convergence_of_weightedNorm_step hW (div_nonneg (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)) fun t ↦ (hstep t).trans
      (mul_le_mul_of_nonneg_right (cond_ratio_mono (by linarith) hκ)
        (Matrix.weightedNorm_nonneg W (w t)))

/-- Condition-number upper bound for `AutoAdam`: under bounded initialization for `L₁` (`C₁₁, C₁₂`)
and `L₂` (`C₂₁, C₂₂`) with `A ≠ 0`, `κ₂(M_sym) ≤ C₁₂ / C₁₁ + C₁₂ / C₂₁`. -/
theorem corollary_condnum_autoAdam_cond_le {A : Matrix ι ι ℝ} (hA : A ≠ 0)
    {w₀ : EuclideanSpace ℝ ι} {C₁₁ C₁₂ C₂₁ C₂₂ : ℝ}
    (hInit₁ : IsBoundedInitWith Matrix.isSymm_one 0 w₀ C₁₁ C₁₂)
    (hInit₂ : IsBoundedInitWith (isSymm_transpose_mul_self A) 0 w₀ C₂₁ C₂₂)
    (hM : (autoAdamSymmPrecond A w₀).PosDef) :
    hM.spectralCond ≤ C₁₂ / C₁₁ + C₁₂ / C₂₁ := by
  have hlmax₁ : (Matrix.isSymm_one (n := ι)).maxEigenvalue = 1 := maxEigenvalue_one
  have hlmax₂_pos := maxEigenvalue_transpose_mul_self_pos hA
  have hv₁ := hInit₁.ne_zero_of_one
  let v₁ := w₀.ofLp; let v₂ := (Aᵀ * A) *ᵥ w₀.ofLp
  let B₁ : Matrix ι ι ℝ := (absDiag v₁)⁻¹
  let B₂ : Matrix ι ι ℝ := invSqrtAbsDiag v₂ * (Aᵀ * A) * invSqrtAbsDiag v₂
  have hB₁_symm : B₁.IsSymm := (absDiag_posDef_of_ne_zero hv₁).inv.isHermitian.isSymm
  have hB₂_symm : B₂.IsSymm := by
    dsimp [B₂]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      (invSqrtAbsDiag_isSymm v₂).eq, (isSymm_transpose_mul_self A).eq]; simp only [Matrix.mul_assoc]
  have hB₁_max : hB₁_symm.maxEigenvalue ≤ 1 / C₁₁ := by
    refine hB₁_symm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [dotProduct_inv_absDiag_mulVec hv₁ c, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvi : C₁₁ ≤ |v₁ i| := by
      simpa only [quadraticGrad_zero_linear, toEuclideanLin_one_apply, hlmax₁, mul_one] using
        (hInit₁.2.2 i).1
    calc |v₁ i|⁻¹ * c i ^ 2 ≤ (1 / C₁₁) * c i ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ hInit₁.1 hvi) (sq_nonneg _)
      _ = 1 / C₁₁ * (c i * c i) := by ring
  have hB₂_max : hB₂_symm.maxEigenvalue ≤ 1 / C₂₁ :=
    hB₂_symm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦
      invSqrt_sandwich_quad_upper hlmax₂_pos hInit₂.1
        (fun i ↦ by
          simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using (hInit₂.2.2 i).1)
        (fun d ↦ (isSymm_transpose_mul_self A).dotProduct_mulVec_le_maxEigenvalue_mul d) c
  have hM_max : hM.isHermitian.isSymm.maxEigenvalue ≤ 1 / C₁₁ + 1 / C₂₁ := by
    have hadd := hB₁_symm.maxEigenvalue_add_le hB₂_symm
    have hcongr := isSymm_maxEigenvalue_congr hM.isHermitian.isSymm (hB₁_symm.add hB₂_symm)
      (autoAdamSymmPrecond_def A w₀)
    linarith
  have hM_min : 1 / C₁₂ ≤ hM.isHermitian.isSymm.minEigenvalue := by
    refine hM.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have hd_nonneg : 0 ≤ c ⬝ᵥ (B₂ *ᵥ c) := by
      rw [dotProduct_sandwich_invSqrtAbsDiag v₂ (Aᵀ * A) c]
      simpa only [star_trivial] using
        (posSemidef_transpose_mul_self A).dotProduct_mulVec_nonneg (invSqrtAbsDiag v₂ *ᵥ c)
    have hB₁_ge : (1 / C₁₂) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (B₁ *ᵥ c) := by
      rw [dotProduct_inv_absDiag_mulVec hv₁ c, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hvi : |v₁ i| ≤ C₁₂ := by
        simpa only [quadraticGrad_zero_linear, toEuclideanLin_one_apply, hlmax₁, mul_one] using
          (hInit₁.2.2 i).2
      calc 1 / C₁₂ * (c i * c i) = (1 / C₁₂) * c i ^ 2 := by ring
        _ ≤ |v₁ i|⁻¹ * c i ^ 2 := mul_le_mul_of_nonneg_right
            (by rw [one_div]; exact inv_anti₀ (abs_pos.mpr (hv₁ i)) hvi) (sq_nonneg _)
    rw [autoAdamSymmPrecond_def, Matrix.add_mulVec, dotProduct_add]; linarith
  rw [Matrix.PosDef.spectralCond_def]
  calc hM.isHermitian.isSymm.maxEigenvalue / hM.isHermitian.isSymm.minEigenvalue
      ≤ (1 / C₁₁ + 1 / C₂₁) / (1 / C₁₂) :=
        div_le_div₀ (by linarith [hM.maxEigenvalue_pos]) hM_max (one_div_pos.mpr hInit₁.2.1) hM_min
    _ = C₁₂ / C₁₁ + C₁₂ / C₂₁ := by field_simp [hInit₁.1.ne', hInit₁.2.1.ne', hInit₂.1.ne']

/-- Linear convergence of `AutoAdam` without bias correction under bounded initialization with
sharp contraction factor `(C₁₂ / C₁₁ + C₁₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₁₂ / C₂₁ + 1)`. -/
theorem corollary_condnum_autoAdam_repaired {A : Matrix ι ι ℝ} (hA : A ≠ 0)
    {w₀ : EuclideanSpace ℝ ι} {C₁₁ C₁₂ C₂₁ C₂₂ : ℝ}
    (hInit₁ : IsBoundedInitWith Matrix.isSymm_one 0 w₀ C₁₁ C₁₂)
    (hInit₂ : IsBoundedInitWith (isSymm_transpose_mul_self A) 0 w₀ C₂₁ C₂₂) :
    let hW : (autoAdamWeightMatrix A w₀).PosDef := autoAdamWeightMatrix_posDef
      hInit₁.ne_zero_of_one (hInit₂.ne_zero_of_transpose_mul_self hA)
    ∃ η > 0, IsWeightedLinearlyConvergent hW
      (fun t ↦ (noBiasAutoAdamRollout 2 0 1 η
        ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ t).params)
      ((C₁₂ / C₁₁ + C₁₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₁₂ / C₂₁ + 1)) := by
  intro hW
  let hM : (autoAdamSymmPrecond A w₀).PosDef := autoAdamSymmPrecond_posDef hInit₁.ne_zero_of_one
  obtain ⟨η, hη, hstep, _, _, _, _⟩ := theorem_main_result_autoAdam A w₀
    hInit₁.ne_zero_of_one (hInit₂.ne_zero_of_transpose_mul_self hA)
  exact ⟨η, hη, linear_convergence_of_cond_le hW hM.one_le_spectralCond
    (corollary_condnum_autoAdam_cond_le hA hInit₁ hInit₂ hM) hstep⟩

/-- Conditional linear convergence of `AutoAdam` without bias correction: when `C₁₂ ≤ C₂₂`, the
contraction factor `(C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1)` holds. -/
theorem corollary_condnum_autoAdam_of_le {A : Matrix ι ι ℝ} (hA : A ≠ 0)
    {w₀ : EuclideanSpace ℝ ι} {C₁₁ C₁₂ C₂₁ C₂₂ : ℝ}
    (hInit₁ : IsBoundedInitWith Matrix.isSymm_one 0 w₀ C₁₁ C₁₂)
    (hInit₂ : IsBoundedInitWith (isSymm_transpose_mul_self A) 0 w₀ C₂₁ C₂₂)
    (hC : C₁₂ ≤ C₂₂) :
    let hW : (autoAdamWeightMatrix A w₀).PosDef := autoAdamWeightMatrix_posDef
      hInit₁.ne_zero_of_one (hInit₂.ne_zero_of_transpose_mul_self hA)
    ∃ η > 0, IsWeightedLinearlyConvergent hW
      (fun t ↦ (noBiasAutoAdamRollout 2 0 1 η
        ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ t).params)
      ((C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1)) := by
  intro hW
  let hM : (autoAdamSymmPrecond A w₀).PosDef := autoAdamSymmPrecond_posDef hInit₁.ne_zero_of_one
  obtain ⟨η, hη, hstep, _, _, _, _⟩ := theorem_main_result_autoAdam A w₀
    hInit₁.ne_zero_of_one (hInit₂.ne_zero_of_transpose_mul_self hA)
  have hcond_le : hM.spectralCond ≤ C₁₂ / C₁₁ + C₂₂ / C₂₁ :=
    (corollary_condnum_autoAdam_cond_le hA hInit₁ hInit₂ hM).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hC hInit₂.1.le))
  exact ⟨η, hη, linear_convergence_of_cond_le hW hM.one_le_spectralCond hcond_le hstep⟩

/-- Condition-number upper bound for `Adam`: under bounded initialization for the composite loss
`L` with constants `C₁, C₂`, `κ₂(M_Adam_sym) ≤ (C₂ / C₁) * κ₂(1 + Aᵀ A)`. -/
theorem corollary_condnum_adam_cond_le {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι} {C₁ C₂ : ℝ}
    (hInit : IsBoundedInitWith (Matrix.isSymm_one.add (isSymm_transpose_mul_self A)) 0 w₀ C₁ C₂)
    (hW : (adamWeightMatrix A).PosDef) (hM : (adamSymmPrecond A w₀).PosDef) :
    hM.spectralCond ≤ (C₂ / C₁) * hW.spectralCond := by
  let hH := Matrix.isSymm_one.add (isSymm_transpose_mul_self A)
  have hlmax_pos : 0 < hH.maxEigenvalue := by
    rw [isSymm_maxEigenvalue_congr hH hW.isHermitian.isSymm rfl]; exact hW.maxEigenvalue_pos
  have hlmin_pos : 0 < hH.minEigenvalue := by
    rw [isSymm_minEigenvalue_congr hH hW.isHermitian.isSymm rfl]; exact hW.isSymm_minEigenvalue_pos
  have hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0 := fun i ↦ by
    simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using
      hInit.grad_ofLp_ne_zero hlmax_pos i
  have hM_max : hM.isHermitian.isSymm.maxEigenvalue ≤ 1 / C₁ :=
    hM.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [adamSymmPrecond_def]
      exact invSqrt_sandwich_quad_upper hlmax_pos hInit.1
        (fun i ↦ by
          simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using (hInit.2.2 i).1)
        (fun d ↦ hH.dotProduct_mulVec_le_maxEigenvalue_mul d) c
  have hM_min : hH.minEigenvalue / (C₂ * hH.maxEigenvalue) ≤
      hM.isHermitian.isSymm.minEigenvalue :=
    hM.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [adamSymmPrecond_def]
      exact invSqrt_sandwich_quad_lower hlmin_pos.le hv
        (fun i ↦ by
          simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using (hInit.2.2 i).2)
        (fun d ↦ hH.minEigenvalue_mul_dotProduct_le d) c
  rw [Matrix.PosDef.spectralCond_def, Matrix.PosDef.spectralCond_def,
    isSymm_maxEigenvalue_congr hW.isHermitian.isSymm hH rfl,
    isSymm_minEigenvalue_congr hW.isHermitian.isSymm hH rfl]
  calc hM.isHermitian.isSymm.maxEigenvalue / hM.isHermitian.isSymm.minEigenvalue
      ≤ (1 / C₁) / (hH.minEigenvalue / (C₂ * hH.maxEigenvalue)) :=
        div_le_div₀ (by linarith [hM.maxEigenvalue_pos]) hM_max
          (div_pos hlmin_pos (mul_pos hInit.2.1 hlmax_pos)) hM_min
    _ = (C₂ / C₁) * (hH.maxEigenvalue / hH.minEigenvalue) := by
        field_simp [hInit.1.ne', hInit.2.1.ne', hlmin_pos.ne', hlmax_pos.ne']

/-- Linear convergence of `Adam` without bias correction under bounded initialization for the
composite loss `L` with constants `C₁, C₂`. -/
theorem corollary_condnum_adam {A : Matrix ι ι ℝ} {w₀ : EuclideanSpace ℝ ι} {C₁ C₂ : ℝ}
    (hInit : IsBoundedInitWith (Matrix.isSymm_one.add (isSymm_transpose_mul_self A)) 0 w₀ C₁ C₂) :
    let hW : (adamWeightMatrix A).PosDef := adamWeightMatrix_posDef A
    ∃ η > 0, IsWeightedLinearlyConvergent hW
      (fun t ↦ (noBiasAdamRollout 0 1 η (quadraticGrad (1 + Aᵀ * A) 0) w₀ t).params)
      (((C₂ / C₁) * hW.spectralCond - 1) / ((C₂ / C₁) * hW.spectralCond + 1)) := by
  intro hW
  have hv : ∀ i, ((1 + Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0 := fun i ↦ by
    simpa only [quadraticGrad_zero_linear, toEuclideanLin_ofLp] using
      hInit.grad_ofLp_ne_zero (maxEigenvalue_one_add_transpose_mul_self_pos A) i
  let hM : (adamSymmPrecond A w₀).PosDef := adamSymmPrecond_posDef hv
  obtain ⟨η, hη, hstep, _, _, _, _⟩ := theorem_main_result_adam A w₀ hv
  exact ⟨η, hη, linear_convergence_of_cond_le hW hM.one_le_spectralCond
    (corollary_condnum_adam_cond_le hInit hW hM) hstep⟩

end CorollaryCondNum

/-! ### Explicit `Fin 2` Counterexample to the Unguarded Printed Corollary 1.1 Formula -/

section Counterexample

private lemma dotProduct_fin_two (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 :=
  Fin.sum_univ_two _

private lemma mulVec_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matrix_mul_fin_two (M N : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma quad_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      x 0 * (M 0 0 * x 0 + M 0 1 * x 1) + x 1 * (M 1 0 * x 0 + M 1 1 * x 1) := by
  rw [dotProduct_fin_two, mulVec_fin_two, mulVec_fin_two]

private lemma sq_sqrt_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : (Real.sqrt a * b) ^ 2 = a * b ^ 2 := by
  rw [mul_pow, Real.sq_sqrt ha]

private lemma mul_self_sqrt_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (Real.sqrt a * b) * (Real.sqrt a * b) = a * b ^ 2 := by rw [← sq, sq_sqrt_mul ha]

/-- Explicit `Fin 2` counterexample showing that when `C₁₂ > C₂₂`, the contraction bound
`(C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1)` fails: for
`A = (1 / 101) • !![9900, 2000; -20, 99]`, `w₀ = ![-1, 5]`, `C₁₁ = 1`, `C₁₂ = 5`,
`C₂₁ = 1 / 500`, and `C₂₂ = 1 / 100`, all hypotheses hold (`IsUnit A`, `(Aᵀ * A).PosDef`,
bounded initialization for `L₁` and `L₂`, nonvanishing initial gradients, and `w₀ ≠ 0`), yet
`C₁₂ / C₁₁ + C₂₂ / C₂₁ = 10 < κ₂(M_sym)` and the one-step `W`-weighted contraction ratio at
`w₀` strictly exceeds `9 / 11` both at the optimal spectral step size and for every `η : ℝ`. -/
theorem corollary_condnum_printed_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 101 : ℝ) • Matrix.of ![![9900, 2000], ![-20, 99]]
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 5]
    let C₁₁ : ℝ := 1
    let C₁₂ : ℝ := 5
    let C₂₁ : ℝ := 1 / 500
    let C₂₂ : ℝ := 1 / 100
    ∃ (hv₁ : ∀ i, w₀.ofLp i ≠ 0),
      let W := autoAdamWeightMatrix A w₀
      let hM : (autoAdamSymmPrecond A w₀).PosDef := autoAdamSymmPrecond_posDef hv₁
      let w := fun η t ↦
        (noBiasAutoAdamRollout 2 0 1 η
          ![quadraticGrad 1 0, quadraticGrad (Aᵀ * A) 0] w₀ t).params
      (∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0) ∧
      w₀ ≠ 0 ∧
      IsUnit A ∧
      (Aᵀ * A).PosDef ∧
      IsBoundedInitWith Matrix.isSymm_one 0 w₀ C₁₁ C₁₂ ∧
      IsBoundedInitWith (isSymm_transpose_mul_self A) 0 w₀ C₂₁ C₂₂ ∧
      C₁₂ / C₁₁ + C₂₂ / C₂₁ < hM.spectralCond ∧
      (C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1) <
        Matrix.weightedNorm W (w (2 * optimalSpectralStepsize hM.isHermitian.isSymm) 1) /
          Matrix.weightedNorm W (w (2 * optimalSpectralStepsize hM.isHermitian.isSymm) 0) ∧
      ∀ η : ℝ,
        (C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1) <
          Matrix.weightedNorm W (w η 1) / Matrix.weightedNorm W (w η 0) := by
  intro A w₀ C₁₁ C₁₂ C₂₁ C₂₂
  have hA_entry : A 0 0 = 9900 / 101 ∧ A 0 1 = 2000 / 101 ∧ A 1 0 = -20 / 101 ∧
      A 1 1 = 99 / 101 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [A] <;> norm_num
  have hATA_entry : (Aᵀ * A) 0 0 = 970400 / 101 ∧ (Aᵀ * A) 0 1 = 196020 / 101 ∧
      (Aᵀ * A) 1 0 = 196020 / 101 ∧ (Aᵀ * A) 1 1 = 39701 / 101 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [matrix_mul_fin_two] <;> simp only [Matrix.transpose_apply,
      hA_entry.1, hA_entry.2.1, hA_entry.2.2.1, hA_entry.2.2.2] <;> norm_num
  have hA_unit : IsUnit A := by
    have hdet : A.det = 100 := by
      rw [Matrix.det_fin_two, hA_entry.1, hA_entry.2.1, hA_entry.2.2.1, hA_entry.2.2.2]; norm_num
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (hdet ▸ by norm_num)
  have hATA_pd : (Aᵀ * A).PosDef :=
    (Matrix.isUnit_iff_posDef_of_transpose_mul_self rfl).mp hA_unit
  have hv₁ : ∀ i, w₀.ofLp i ≠ 0 := by intro i; fin_cases i <;> simp [w₀]
  have hv₂_val : ((Aᵀ * A) *ᵥ w₀.ofLp) 0 = 9700 / 101 ∧
      ((Aᵀ * A) *ᵥ w₀.ofLp) 1 = 2485 / 101 := by
    refine ⟨?_, ?_⟩ <;> rw [mulVec_fin_two] <;> simp only [w₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, hATA_entry.1, hATA_entry.2.1, hATA_entry.2.2.1, hATA_entry.2.2.2] <;>
      norm_num
  have hv₂ : ∀ i, ((Aᵀ * A) *ᵥ w₀.ofLp) i ≠ 0 := by
    intro i; fin_cases i <;> simp [hv₂_val.1, hv₂_val.2]
  have hlmax_ATA : (isSymm_transpose_mul_self A).maxEigenvalue = 10000 := by
    refine le_antisymm ?_ ?_
    · refine (isSymm_transpose_mul_self A).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      rw [quad_fin_two, dotProduct_fin_two, hATA_entry.1, hATA_entry.2.1, hATA_entry.2.2.1,
        hATA_entry.2.2.2]
      nlinarith [sq_nonneg (20 * c 0 - 99 * c 1)]
    · let v : Fin 2 → ℝ := ![99, 20]
      have hv_ne : v ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; norm_num [v] at h1
      have heig : (Aᵀ * A) *ᵥ v = (10000 : ℝ) • v := by
        ext i; fin_cases i <;> rw [mulVec_fin_two] <;>
          simp [v, hATA_entry.1, hATA_entry.2.1, hATA_entry.2.2.1, hATA_entry.2.2.2] <;> norm_num
      exact ((isSymm_transpose_mul_self A).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2
  have hInit₁ : IsBoundedInitWith Matrix.isSymm_one 0 w₀ C₁₁ C₁₂ := by
    refine ⟨by norm_num [C₁₁], by norm_num [C₁₂], fun i ↦ ?_⟩
    rw [maxEigenvalue_one, mul_one, mul_one]; fin_cases i <;> simp [w₀, C₁₁, C₁₂]
  have hInit₂ : IsBoundedInitWith (isSymm_transpose_mul_self A) 0 w₀ C₂₁ C₂₂ := by
    refine ⟨by norm_num [C₂₁], by norm_num [C₂₂], fun i ↦ ?_⟩
    rw [hlmax_ATA]; simp only [quadraticGrad_zero_linear, toEuclideanLin_ofLp]
    rcases i with ⟨_ | _ | n, hn⟩
    · change C₂₁ * 10000 ≤ |((Aᵀ * A) *ᵥ w₀.ofLp) 0| ∧ |((Aᵀ * A) *ᵥ w₀.ofLp) 0| ≤ C₂₂ * 10000
      rw [hv₂_val.1]; dsimp [C₂₁, C₂₂]; norm_num
    · change C₂₁ * 10000 ≤ |((Aᵀ * A) *ᵥ w₀.ofLp) 1| ∧ |((Aᵀ * A) *ᵥ w₀.ofLp) 1| ≤ C₂₂ * 10000
      rw [hv₂_val.2]; dsimp [C₂₁, C₂₂]; norm_num
    · omega
  refine ⟨hv₁, ?_⟩
  intro W hM w
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h0) 0; norm_num [w₀] at h1
  have hC_sum : C₁₂ / C₁₁ + C₂₂ / C₂₁ = 10 := by norm_num [C₁₁, C₁₂, C₂₁, C₂₂]
  have hC_ratio : (C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1) = 9 / 11 := by
    rw [hC_sum]; norm_num
  have habs₁ : |w₀.ofLp 0| = 1 ∧ |w₀.ofLp 1| = 5 := by refine ⟨?_, ?_⟩ <;> simp [w₀]
  have habs₂ : |((Aᵀ * A) *ᵥ w₀.ofLp) 0| = 9700 / 101 ∧
      |((Aᵀ * A) *ᵥ w₀.ofLp) 1| = 2485 / 101 := by
    rw [hv₂_val.1, hv₂_val.2]; exact ⟨abs_of_pos (by norm_num), abs_of_pos (by norm_num)⟩
  have hquad_symm : ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (autoAdamSymmPrecond A w₀ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 / 5 +
        (invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) *ᵥ x) ⬝ᵥ
          ((Aᵀ * A) *ᵥ (invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) *ᵥ x)) := fun x ↦ by
    rw [autoAdamSymmPrecond_def, Matrix.add_mulVec, dotProduct_add,
      dotProduct_inv_absDiag_mulVec hv₁ x, dotProduct_sandwich_invSqrtAbsDiag, Fin.sum_univ_two,
      habs₁.1, habs₁.2]; ring
  have hM_max_gt : 100 < hM.isHermitian.isSymm.maxEigenvalue := by
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have hR_e₀ : invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) *ᵥ e₀ =
        ![(Real.sqrt (9700 / 101))⁻¹, 0] := by
      ext i; rw [invSqrtAbsDiag_def, Matrix.mulVec_diagonal]
      fin_cases i <;> simp [e₀, habs₂.1, habs₂.2]
    have hquad_e₀ : e₀ ⬝ᵥ (autoAdamSymmPrecond A w₀ *ᵥ e₀) = 9801 / 97 := by
      rw [hquad_symm, hR_e₀, quad_fin_two, hATA_entry.1, hATA_entry.2.1, hATA_entry.2.2.1,
        hATA_entry.2.2.2]
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_mul]
      rw [show (Real.sqrt (9700 / 101))⁻¹ * ((970400 / 101) * (Real.sqrt (9700 / 101))⁻¹) =
        ((Real.sqrt (9700 / 101)) ^ 2)⁻¹ * (970400 / 101) by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    have hle := hM.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul e₀
    rw [hquad_e₀, (by simp [e₀] : e₀ ⬝ᵥ e₀ = 1), mul_one] at hle; linarith
  have hM_min_lt : hM.isHermitian.isSymm.minEigenvalue < 1 / 2 := by
    let u : Fin 2 → ℝ := ![-20, 99]
    let z : Fin 2 → ℝ := fun i ↦ Real.sqrt |((Aᵀ * A) *ᵥ w₀.ofLp) i| * u i
    have hR_z : invSqrtAbsDiag ((Aᵀ * A) *ᵥ w₀.ofLp) *ᵥ z = u := by
      ext i; rw [invSqrtAbsDiag_def, Matrix.mulVec_diagonal]; dsimp [z]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr (hv₂ i))).ne', one_mul]
    have hz_dot : z ⬝ᵥ z = 28235485 / 101 := by
      rw [dotProduct_fin_two]; dsimp [z, u]; rw [habs₂.1, habs₂.2]
      rw [mul_self_sqrt_mul (by norm_num), mul_self_sqrt_mul (by norm_num)]; norm_num
    have hquad_z : z ⬝ᵥ (autoAdamSymmPrecond A w₀ *ᵥ z) = 9781398 / 101 := by
      rw [hquad_symm, hR_z, quad_fin_two, hATA_entry.1, hATA_entry.2.1, hATA_entry.2.2.1,
        hATA_entry.2.2.2]; dsimp [z, u]
      rw [habs₂.1, habs₂.2, sq_sqrt_mul (by norm_num), sq_sqrt_mul (by norm_num)]; norm_num
    have hle := hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le z
    rw [hz_dot, hquad_z] at hle; linarith
  have hcond_gt : C₁₂ / C₁₁ + C₂₂ / C₂₁ < hM.spectralCond := by
    rw [hC_sum, Matrix.PosDef.spectralCond_def, lt_div_iff₀ hM.isSymm_minEigenvalue_pos]; linarith
  have hW_entry : W 0 0 = 980100 / 101 ∧ W 0 1 = 196020 / 101 ∧ W 1 0 = 196020 / 101 ∧
      W 1 1 = 40198 / 101 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [W] <;>
      rw [autoAdamWeightMatrix_def, Matrix.add_apply, matrix_mul_fin_two, absDiag_inv_eq hv₁] <;>
      simp only [absDiag_apply, Matrix.diagonal_apply, ite_true, ite_false,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, habs₁.1, habs₁.2, habs₂.1,
        habs₂.2, hATA_entry.1, hATA_entry.2.1, hATA_entry.2.2.1, hATA_entry.2.2.2] <;> norm_num
  have hW_pd : W.PosDef := autoAdamWeightMatrix_posDef hv₁ hv₂
  have hw0_sq : Matrix.weightedNorm W w₀ ^ 2 = 24850 / 101 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hW_pd.posSemidef, inner_toEuclideanLin_eq_dotProduct,
      quad_fin_two, hW_entry.1, hW_entry.2.1, hW_entry.2.2.1, hW_entry.2.2.2]
    simp only [w₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hw0_wn_pos : 0 < Matrix.weightedNorm W w₀ := lt_of_le_of_ne
    (Matrix.weightedNorm_nonneg W w₀)
    (fun h ↦ hw₀_ne ((Matrix.weightedNorm_eq_zero_iff_of_posDef hW_pd).mp h.symm))
  have hall_η : ∀ η : ℝ,
      (C₁₂ / C₁₁ + C₂₂ / C₂₁ - 1) / (C₁₂ / C₁₁ + C₂₂ / C₂₁ + 1) <
        Matrix.weightedNorm W (w η 1) / Matrix.weightedNorm W (w η 0) := fun η ↦ by
    have hw0_eq : w η 0 = w₀ := rfl
    have hvec : (w η 1).ofLp = w₀.ofLp - (η / 2) •
        ((Matrix.diagonal fun i ↦ |w₀.ofLp i|⁻¹) *ᵥ w₀.ofLp +
          (Matrix.diagonal fun i ↦ |((Aᵀ * A) *ᵥ w₀.ofLp) i|⁻¹) *ᵥ ((Aᵀ * A) *ᵥ w₀.ofLp)) := by
      dsimp only [w]
      rw [noBiasAutoAdamRollout_quadratic_succ η A w₀ hv₁ hv₂ 0, toEuclideanLin_ofLp,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, autoAdamPrecondMatrix_def,
        Matrix.add_mulVec, ← Matrix.mulVec_mulVec, absDiag_inv_eq hv₁, absDiag_inv_eq hv₂]; rfl
    have hw1_0 : (w η 1).ofLp 0 = -1 := by
      rw [hvec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec_diagonal,
        Matrix.mulVec_diagonal, habs₁.1, habs₂.1, hv₂_val.1]; simp only [w₀]; norm_num
    have hw1_1 : (w η 1).ofLp 1 = 5 - η := by
      rw [hvec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec_diagonal,
        Matrix.mulVec_diagonal, habs₁.2, habs₂.2, hv₂_val.2]; simp only [w₀]; norm_num
    have hw1_sq : Matrix.weightedNorm W (w η 1) ^ 2 =
        (24850 - 9940 * η + 40198 * η ^ 2) / 101 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hW_pd.posSemidef, inner_toEuclideanLin_eq_dotProduct,
        quad_fin_two, hW_entry.1, hW_entry.2.1, hW_entry.2.2.1, hW_entry.2.2.2, hw1_0, hw1_1]; ring
    have hlt_wn : (9 / 11 : ℝ) * Matrix.weightedNorm W w₀ < Matrix.weightedNorm W (w η 1) := by
      by_contra hle; push Not at hle
      have hsq_lt : ((9 / 11 : ℝ) * Matrix.weightedNorm W w₀) ^ 2 <
          Matrix.weightedNorm W (w η 1) ^ 2 := by
        rw [mul_pow, hw0_sq, hw1_sq]; nlinarith [sq_nonneg (η - 601370 / 4863958)]
      linarith [pow_le_pow_left₀ (Matrix.weightedNorm_nonneg W (w η 1)) hle 2]
    rw [hC_ratio, hw0_eq, lt_div_iff₀ hw0_wn_pos]; exact hlt_wn
  exact ⟨hv₂, hw₀_ne, hA_unit, hATA_pd, hInit₁, hInit₂, hcond_gt,
    hall_η (2 * optimalSpectralStepsize hM.isHermitian.isSymm), hall_η⟩

end Counterexample

end Papers.arxiv_2510_06684
