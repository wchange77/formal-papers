module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NormalConjugateGradient
public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import Papers.arxiv_2305_19774.Stabilizers

/-!
# Tikhonov Variational Deblurring and Conjugate Gradient Least Squares Stabilizers

This module formalizes the Tikhonov-regularized variational solver, one-step Landweber
stabilizer, and Conjugate Gradient Least Squares (CGLS) StNN pre-processors of
`arXiv:2305.19774v1` (`stabilizers.tex`, Section 4.1, `\eqref{eq:reg_var_recon}`):

1. **Exact Tikhonov variational resolver** (`tikhonovDeblurringObjective`,
   `tikhonovDeblurringMinimizer`): bridged to `ContinuousLinearMap.tikhonovFunctional` /
   `tikhonovMinimizer` and `ContinuousLinearMap.tikhonovOp`, yielding both the universal bound
   `(2 * √(2λ))⁻¹ < 1` for `1 / 8 < λ`
   (`isDeltaStabilizer_tikhonovDeblurringMinimizer_of_gt_one_eighth`) and the operator-norm bound
   `‖K‖ / (2λ) < 1` for `‖K‖ < 2λ` (`isDeltaStabilizer_tikhonovDeblurringMinimizer`).
2. **Landweber and CGLS pre-processors**: one-step Landweber (`tikhonovOneStepStabilizer`),
   unregularized CGLS (`cglsStabilizer`), and Tikhonov-regularized CGLS (`tikhonovAugmentedOp`,
   `tikhonovCGLSStabilizer`) via `ContinuousLinearMap.normalCGIter`, proved to reach
   `tikhonovDeblurringMinimizer` in at most `n` steps and therefore yield `δ`-stabilizers
   (`isDeltaStabilizer_tikhonovCGLSStabilizer_of_gt_one_eighth`,
   `isDeltaStabilizer_tikhonovCGLSStabilizer`, `exists_iter_isDeltaStabilizer_tikhonovCGLS`).

## Main declarations

* `Papers.arxiv_2305_19774.tikhonovDeblurringObjective`,
  `Papers.arxiv_2305_19774.tikhonovDeblurringMinimizer`,
  `Papers.arxiv_2305_19774.existsUnique_forall_le_tikhonovDeblurringObjective`,
  `Papers.arxiv_2305_19774.tikhonovDeblurringMinimizer_normal_eq`,
  `Papers.arxiv_2305_19774.norm_tikhonovDeblurringMinimizer_sub_le_universal`,
  `Papers.arxiv_2305_19774.norm_tikhonovDeblurringMinimizer_sub_le`,
  `Papers.arxiv_2305_19774.isDeltaStabilizer_tikhonovDeblurringMinimizer_of_gt_one_eighth`,
  `Papers.arxiv_2305_19774.isDeltaStabilizer_tikhonovDeblurringMinimizer`.
* `Papers.arxiv_2305_19774.tikhonovOneStepStabilizer`,
  `Papers.arxiv_2305_19774.isDeltaStabilizer_tikhonovOneStepStabilizer`,
  `Papers.arxiv_2305_19774.cglsStabilizer`,
  `Papers.arxiv_2305_19774.tikhonovAugmentedOp`,
  `Papers.arxiv_2305_19774.tikhonovAugmentedRHS`,
  `Papers.arxiv_2305_19774.tikhonovCGLSStabilizer`,
  `Papers.arxiv_2305_19774.tikhonovCGLSStabilizer_eq_tikhonovDeblurringMinimizer`,
  `Papers.arxiv_2305_19774.isDeltaStabilizer_tikhonovCGLSStabilizer_of_gt_one_eighth`,
  `Papers.arxiv_2305_19774.isDeltaStabilizer_tikhonovCGLSStabilizer`,
  `Papers.arxiv_2305_19774.exists_iter_isDeltaStabilizer_tikhonovCGLS`.

## Source correspondence

* `stabilizers.tex`: Section 4.1 (`\eqref{eq:reg_var_recon}`,
  lines 55–60).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2305_19774

/-! ### Tikhonov variational deblurring and CGLS pre-processors -/

section TikhonovAndCGLS

variable {n : ℕ}

/-- The Tikhonov-regularized least-squares objective functional
`J_λ(x; y^δ) = \frac{1}{2} ‖K x - y^δ‖_2^2 + λ ‖x‖_2^2`. -/
def tikhonovDeblurringObjective
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖K x - y_delta‖ ^ 2 + lam * ‖x‖ ^ 2

theorem tikhonovDeblurringObjective_def
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovDeblurringObjective K y_delta lam x =
      (1 / 2 : ℝ) * ‖K x - y_delta‖ ^ 2 + lam * ‖x‖ ^ 2 := (rfl)

/-- Exact bridge to `ContinuousLinearMap.tikhonovFunctional`:
`tikhonovDeblurringObjective K y^δ λ x = \frac{1}{2} K.tikhonovFunctional y^δ 0 (2λ) x`. -/
theorem tikhonovDeblurringObjective_eq_half_tikhonovFunctional
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovDeblurringObjective K y_delta lam x =
      (1 / 2 : ℝ) * K.toContinuousLinearMap.tikhonovFunctional y_delta 0 (2 * lam) x := by
  have hKx : K.toContinuousLinearMap x = K x := rfl
  rw [tikhonovDeblurringObjective_def, ContinuousLinearMap.tikhonovFunctional_def, hKx, sub_zero]
  ring

/-- Exact bridge to `ContinuousLinearMap.tikhonovQuadObjective`:
`tikhonovDeblurringObjective K y^δ λ x = \frac{1}{2} K.tikhonovQuadObjective (2λ) y^δ x`. -/
theorem tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovDeblurringObjective K y_delta lam x =
      (1 / 2 : ℝ) * K.toContinuousLinearMap.tikhonovQuadObjective (2 * lam) y_delta x := by
  have hKx : K.toContinuousLinearMap x = K x := rfl
  rw [tikhonovDeblurringObjective_def, ContinuousLinearMap.tikhonovQuadObjective_def, hKx]
  ring

/-- The unique global minimizer
`x^*_λ(y^δ) = \arg\min_{x ∈ ℝ^n} \frac{1}{2} ‖K x - y^δ‖_2^2 + λ ‖x‖_2^2` for `0 < lam`, backed
by `ContinuousLinearMap.tikhonovOp`. -/
def tikhonovDeblurringMinimizer
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y_delta : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  K.toContinuousLinearMap.tikhonovOp (mul_pos zero_lt_two hlam) y_delta

theorem tikhonovDeblurringMinimizer_def
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y_delta : EuclideanSpace ℝ (Fin n)) :
    tikhonovDeblurringMinimizer K lam hlam y_delta =
      K.toContinuousLinearMap.tikhonovOp (mul_pos zero_lt_two hlam) y_delta := (rfl)

/-- Bridge to `ContinuousLinearMap.tikhonovMinimizer`. -/
theorem tikhonovDeblurringMinimizer_eq_tikhonovMinimizer
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y_delta : EuclideanSpace ℝ (Fin n)) :
    tikhonovDeblurringMinimizer K lam hlam y_delta =
      K.toContinuousLinearMap.tikhonovMinimizer (mul_pos zero_lt_two hlam) y_delta 0 := by
  have h2 : 0 < 2 * lam := mul_pos zero_lt_two hlam
  have hmin : IsMinOn (K.toContinuousLinearMap.tikhonovQuadObjective (2 * lam) y_delta) Set.univ
      (K.toContinuousLinearMap.tikhonovMinimizer h2 y_delta 0) := fun u _ ↦ by
    have hle := K.toContinuousLinearMap.tikhonovFunctional_tikhonovMinimizer_le h2 y_delta 0 u
    simpa [ContinuousLinearMap.tikhonovQuadObjective_def,
      ContinuousLinearMap.tikhonovFunctional_def] using hle
  rw [tikhonovDeblurringMinimizer_def]
  exact (K.toContinuousLinearMap.eq_tikhonovOp_of_isMinOn h2 y_delta hmin).symm

/-- `tikhonovDeblurringMinimizer K lam hlam y_delta` is the unique global minimizer of
`tikhonovDeblurringObjective K y_delta lam` over `ℝ^n`. -/
theorem existsUnique_forall_le_tikhonovDeblurringObjective
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y_delta : EuclideanSpace ℝ (Fin n)) :
    ∃! x_star : EuclideanSpace ℝ (Fin n),
      ∀ x : EuclideanSpace ℝ (Fin n),
        tikhonovDeblurringObjective K y_delta lam x_star ≤
          tikhonovDeblurringObjective K y_delta lam x := by
  have h2 : 0 < 2 * lam := mul_pos zero_lt_two hlam
  refine ⟨tikhonovDeblurringMinimizer K lam hlam y_delta, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective,
      tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective, tikhonovDeblurringMinimizer_def]
    exact mul_le_mul_of_nonneg_left
      (K.toContinuousLinearMap.isMinOn_tikhonovQuadObjective h2 y_delta (Set.mem_univ x))
      (by norm_num)
  · have hx' : IsMinOn (K.toContinuousLinearMap.tikhonovQuadObjective (2 * lam) y_delta) Set.univ
        x := fun u _ ↦ by
      have hu := hx u
      rw [tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective,
        tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective] at hu
      exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)).mp hu
    rw [tikhonovDeblurringMinimizer_def]
    exact K.toContinuousLinearMap.eq_tikhonovOp_of_isMinOn h2 y_delta hx'

/-- Normal equation `K^* (K x^*) + (2λ) • x^* = K^* y^δ` for `tikhonovDeblurringMinimizer`. -/
theorem tikhonovDeblurringMinimizer_normal_eq
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y_delta : EuclideanSpace ℝ (Fin n)) :
    let K_clm := K.toContinuousLinearMap
    let x_star := tikhonovDeblurringMinimizer K lam hlam y_delta
    K_clm.adjoint (K_clm x_star) + (2 * lam) • x_star = K_clm.adjoint y_delta := by
  have h2 : 0 < 2 * lam := mul_pos zero_lt_two hlam
  simpa [tikhonovDeblurringMinimizer_def, ContinuousLinearMap.tikhonovNormalOp_apply] using
    K.toContinuousLinearMap.tikhonovNormalOp_tikhonovOp h2 y_delta

/-- **Operator-independent universal data-stability bound for Tikhonov deblurring.**
For every operator `K` and every `0 < lam`:
`‖x^*_λ(y₁) - x^*_λ(y₂)‖ ≤ (2 * √(2λ))⁻¹ ‖y₁ - y₂‖`. -/
theorem norm_tikhonovDeblurringMinimizer_sub_le_universal
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖tikhonovDeblurringMinimizer K lam hlam y₁ - tikhonovDeblurringMinimizer K lam hlam y₂‖ ≤
      (2 * Real.sqrt (2 * lam))⁻¹ * ‖y₁ - y₂‖ := by
  have h2 : 0 < 2 * lam := mul_pos zero_lt_two hlam
  rw [tikhonovDeblurringMinimizer_def, tikhonovDeblurringMinimizer_def, ← map_sub]
  exact K.toContinuousLinearMap.norm_tikhonovOp_apply_le h2 (y₁ - y₂)

/-- **Operator-norm Lipschitz bound for Tikhonov deblurring.**
`‖x^*_λ(y₁) - x^*_λ(y₂)‖ ≤ (‖K‖ / (2λ)) ‖y₁ - y₂‖`. -/
theorem norm_tikhonovDeblurringMinimizer_sub_le
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖tikhonovDeblurringMinimizer K lam hlam y₁ - tikhonovDeblurringMinimizer K lam hlam y₂‖ ≤
      (‖K.toContinuousLinearMap‖ / (2 * lam)) * ‖y₁ - y₂‖ := by
  let K_clm := K.toContinuousLinearMap
  let x₁ := tikhonovDeblurringMinimizer K lam hlam y₁
  let x₂ := tikhonovDeblurringMinimizer K lam hlam y₂
  have h1 := tikhonovDeblurringMinimizer_normal_eq K lam hlam y₁
  have h2 := tikhonovDeblurringMinimizer_normal_eq K lam hlam y₂
  have hsub : K_clm.adjoint (K_clm (x₁ - x₂)) + (2 * lam) • (x₁ - x₂) =
      K_clm.adjoint (y₁ - y₂) := by
    calc K_clm.adjoint (K_clm (x₁ - x₂)) + (2 * lam) • (x₁ - x₂)
        = (K_clm.adjoint (K_clm x₁) + (2 * lam) • x₁) -
            (K_clm.adjoint (K_clm x₂) + (2 * lam) • x₂) := by
          simp only [map_sub, smul_sub]
          abel
      _ = K_clm.adjoint y₁ - K_clm.adjoint y₂ := by rw [h1, h2]
      _ = K_clm.adjoint (y₁ - y₂) := (map_sub K_clm.adjoint y₁ y₂).symm
  have hinner : ⟪K_clm.adjoint (K_clm (x₁ - x₂)) + (2 * lam) • (x₁ - x₂), x₁ - x₂⟫_ℝ =
      ‖K_clm (x₁ - x₂)‖ ^ 2 + (2 * lam) * ‖x₁ - x₂‖ ^ 2 := by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hinner_rhs : ⟪K_clm.adjoint (y₁ - y₂), x₁ - x₂⟫_ℝ ≤
      ‖K_clm‖ * ‖y₁ - y₂‖ * ‖x₁ - x₂‖ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc ⟪y₁ - y₂, K_clm (x₁ - x₂)⟫_ℝ
        ≤ ‖y₁ - y₂‖ * ‖K_clm (x₁ - x₂)‖ := real_inner_le_norm _ _
      _ ≤ ‖y₁ - y₂‖ * (‖K_clm‖ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (K_clm.le_opNorm (x₁ - x₂)) (norm_nonneg _)
      _ = ‖K_clm‖ * ‖y₁ - y₂‖ * ‖x₁ - x₂‖ := by ring
  have hcoercive : (2 * lam) * ‖x₁ - x₂‖ ^ 2 ≤ ‖K_clm‖ * ‖y₁ - y₂‖ * ‖x₁ - x₂‖ := by
    have h_nonneg : 0 ≤ ‖K_clm (x₁ - x₂)‖ ^ 2 := sq_nonneg _
    linarith [hsub ▸ hinner]
  change ‖x₁ - x₂‖ ≤ (‖K_clm‖ / (2 * lam)) * ‖y₁ - y₂‖
  by_cases hx : ‖x₁ - x₂‖ = 0
  · rw [hx]
    positivity
  · have hx_pos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hcancel : (2 * lam) * ‖x₁ - x₂‖ ≤ ‖K_clm‖ * ‖y₁ - y₂‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos zero_lt_two hlam)]
    linarith

/-- **Universal Tikhonov `δ`-stabilizer theorem (`1 / 8 < λ`).**
Independent of `‖K‖`, whenever `1 / 8 < lam`, the Tikhonov resolver
`tikhonovDeblurringMinimizer K lam hlam` is a `δ`-stabilizer with constant
`(2 * √(2λ))⁻¹ ∈ [0, 1)`. -/
theorem isDeltaStabilizer_tikhonovDeblurringMinimizer_of_gt_one_eighth
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hlam_gt : (1 / 8 : ℝ) < lam) :
    IsDeltaStabilizerWith X K δ (tikhonovDeblurringMinimizer K lam hlam)
      ((2 * Real.sqrt (2 * lam))⁻¹) where
  continuous_stabilizer :=
    (K.toContinuousLinearMap.tikhonovOp (mul_pos zero_lt_two hlam)).continuous
  constant_mem_Ico := by
    refine ⟨by positivity, ?_⟩
    have hq : (1 / 4 : ℝ) < 2 * lam := by linarith
    have hrt : (1 / 2 : ℝ) < Real.sqrt (2 * lam) := by
      have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h12]
      exact Real.sqrt_lt_sqrt (by norm_num) hq
    have hden : 1 < 2 * Real.sqrt (2 * lam) := by linarith
    exact inv_lt_one_of_one_lt₀ hden
  hasStabilizerConstant := by
    rw [hasStabilizerConstant_iff]
    refine ⟨by positivity, fun x _ e _ ↦ ?_⟩
    rw [noisyObservation_def]
    simpa using norm_tikhonovDeblurringMinimizer_sub_le_universal K lam hlam (K x + e) (K x)

/-- Whenever `‖K‖ < 2λ`, the Tikhonov variational resolver `tikhonovDeblurringMinimizer K lam hlam`
is a continuous `δ`-stabilizer with constant `L^δ_φ = ‖K‖ / (2λ) ∈ [0, 1)`. -/
theorem isDeltaStabilizer_tikhonovDeblurringMinimizer
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hK : ‖K.toContinuousLinearMap‖ < 2 * lam) :
    IsDeltaStabilizerWith X K δ (tikhonovDeblurringMinimizer K lam hlam)
      (‖K.toContinuousLinearMap‖ / (2 * lam)) where
  continuous_stabilizer :=
    (K.toContinuousLinearMap.tikhonovOp (mul_pos zero_lt_two hlam)).continuous
  constant_mem_Ico := ⟨by positivity, (div_lt_one (mul_pos zero_lt_two hlam)).mpr hK⟩
  hasStabilizerConstant := by
    rw [hasStabilizerConstant_iff]
    refine ⟨by positivity, fun x _ e _ ↦ ?_⟩
    rw [noisyObservation_def]
    simpa using norm_tikhonovDeblurringMinimizer_sub_le K lam hlam (K x + e) (K x)

/-- Concrete `1`-step Landweber iterative solver `φ_1(y^δ) = τ K^* y^δ` (starting from `x^{(0)} = 0`
with step size `τ`). -/
def tikhonovOneStepStabilizer
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  iterativeStabilizer
    (fun _ x y_delta ↦ x - τ • (K.adjoint (K x - y_delta))) 0 1

@[simp, grind =]
theorem tikhonovOneStepStabilizer_apply
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (y_delta : EuclideanSpace ℝ (Fin n)) :
    tikhonovOneStepStabilizer K τ y_delta = τ • K.adjoint y_delta := by
  simp [tikhonovOneStepStabilizer, iterativeStabilizer_def]

/-- For `0 ≤ τ` with `τ ‖K^*‖ < 1`, `tikhonovOneStepStabilizer K τ` is a `δ`-stabilizer with
`L^δ_{φ_1} = τ ‖K^*‖ ∈ [0, 1)`. -/
theorem isDeltaStabilizer_tikhonovOneStepStabilizer
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτK : τ * ‖K.adjoint.toContinuousLinearMap‖ < 1) :
    IsDeltaStabilizerWith X K δ (tikhonovOneStepStabilizer K τ)
      (τ * ‖K.adjoint.toContinuousLinearMap‖) where
  continuous_stabilizer := by
    have hfun : tikhonovOneStepStabilizer K τ = fun y ↦ τ • K.adjoint y :=
      funext (tikhonovOneStepStabilizer_apply K τ)
    rw [hfun]
    exact (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ τ).smul
      K.adjoint.continuous_of_finiteDimensional
  constant_mem_Ico := ⟨by positivity, hτK⟩
  hasStabilizerConstant := by
    rw [hasStabilizerConstant_iff]
    refine ⟨by positivity, fun x _ e _ ↦ ?_⟩
    rw [tikhonovOneStepStabilizer_apply, tikhonovOneStepStabilizer_apply, ← smul_sub, ← map_sub,
      noisyObservation_sub_noiseless, norm_smul, Real.norm_of_nonneg hτ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (K.adjoint.toContinuousLinearMap.le_opNorm e) hτ

/-- The `M`-th unregularized CGLS iterate `x^{(M)}` for `K x = y^δ` starting from `x₀`, backed by
`ContinuousLinearMap.normalCGIter`. -/
def cglsStabilizer
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (y_delta : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (K.toContinuousLinearMap.normalCGIter y_delta x₀ M).x

theorem cglsStabilizer_def
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (y_delta : EuclideanSpace ℝ (Fin n)) :
    cglsStabilizer K x₀ M y_delta =
      (K.toContinuousLinearMap.normalCGIter y_delta x₀ M).x := (rfl)

@[simp, grind =]
theorem cglsStabilizer_zero
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ y_delta : EuclideanSpace ℝ (Fin n)) :
    cglsStabilizer K x₀ 0 y_delta = x₀ := (rfl)

private def tikhonovAugVec (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ u i) (fun i ↦ v i))

private lemma tikhonovAugVec_castAdd (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tikhonovAugVec u v (Fin.castAdd n i) = u i := by
  dsimp [tikhonovAugVec]
  exact Fin.addCases_left i

private lemma tikhonovAugVec_natAdd (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tikhonovAugVec u v (Fin.natAdd n i) = v i := by
  dsimp [tikhonovAugVec]
  exact Fin.addCases_right i

private lemma tikhonovAugVec_sub (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n)) :
    tikhonovAugVec u₁ v₁ - tikhonovAugVec u₂ v₂ = tikhonovAugVec (u₁ - u₂) (v₁ - v₂) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · rw [PiLp.sub_apply, tikhonovAugVec_castAdd, tikhonovAugVec_castAdd, tikhonovAugVec_castAdd,
      PiLp.sub_apply]
  · rw [PiLp.sub_apply, tikhonovAugVec_natAdd, tikhonovAugVec_natAdd, tikhonovAugVec_natAdd,
      PiLp.sub_apply]

private lemma norm_sq_tikhonovAugVec (u v : EuclideanSpace ℝ (Fin n)) :
    ‖tikhonovAugVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [tikhonovAugVec_castAdd]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [tikhonovAugVec_natAdd]

/-- Augmented Tikhonov operator `x ↦ (K x, √(2λ) x)` in `EuclideanSpace ℝ (Fin (n + n))` so that
least squares matches `\frac{1}{2} ‖K x - y^δ‖_2^2 + λ ‖x‖_2^2`. -/
def tikhonovAugmentedOp
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ tikhonovAugVec (K x) (Real.sqrt (2 * lam) • x)
      map_add' := fun u v ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · rw [PiLp.add_apply, tikhonovAugVec_castAdd, tikhonovAugVec_castAdd,
            tikhonovAugVec_castAdd, map_add, PiLp.add_apply]
        · rw [PiLp.add_apply, tikhonovAugVec_natAdd, tikhonovAugVec_natAdd,
            tikhonovAugVec_natAdd, smul_add, PiLp.add_apply]
      map_smul' := fun c u ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · rw [PiLp.smul_apply, tikhonovAugVec_castAdd, tikhonovAugVec_castAdd, map_smul,
            PiLp.smul_apply, RingHom.id_apply]
        · rw [PiLp.smul_apply, tikhonovAugVec_natAdd, tikhonovAugVec_natAdd,
            smul_comm, PiLp.smul_apply, RingHom.id_apply] }

/-- Augmented right-hand side `(y^δ, 0)` in `EuclideanSpace ℝ (Fin (n + n))`. -/
def tikhonovAugmentedRHS (y_delta : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  tikhonovAugVec y_delta 0

theorem norm_sq_tikhonovAugmentedOp_sub
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) (y_delta x : EuclideanSpace ℝ (Fin n)) :
    ‖tikhonovAugmentedOp K lam x - tikhonovAugmentedRHS y_delta‖ ^ 2 =
      2 * tikhonovDeblurringObjective K y_delta lam x := by
  change ‖tikhonovAugVec (K x) (Real.sqrt (2 * lam) • x) - tikhonovAugVec y_delta 0‖ ^ 2 = _
  rw [tikhonovAugVec_sub, norm_sq_tikhonovAugVec, sub_zero, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith), tikhonovDeblurringObjective_def]
  ring

/-- The `M`-th Tikhonov-regularized CGLS iterate `x^{(M)}` backed by
`ContinuousLinearMap.normalCGIter` applied to
`(tikhonovAugmentedOp K lam, tikhonovAugmentedRHS y_delta)`. -/
def tikhonovCGLSStabilizer
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (y_delta : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((tikhonovAugmentedOp K lam).normalCGIter (tikhonovAugmentedRHS y_delta) x₀ M).x

theorem tikhonovCGLSStabilizer_def
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (y_delta : EuclideanSpace ℝ (Fin n)) :
    tikhonovCGLSStabilizer K lam x₀ M y_delta =
      ((tikhonovAugmentedOp K lam).normalCGIter (tikhonovAugmentedRHS y_delta) x₀ M).x := (rfl)

/-- **Finite-Step Tikhonov CGLS Convergence.**
For any `0 < lam`, any starting iterate `x₀`, and any iteration budget `M ≥ n`, the `M`-th
Tikhonov-regularized CGLS iterate equals the exact global Tikhonov minimizer
`tikhonovDeblurringMinimizer K lam hlam y_delta`. -/
theorem tikhonovCGLSStabilizer_eq_tikhonovDeblurringMinimizer
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {M : ℕ} (hM : n ≤ M) (y_delta : EuclideanSpace ℝ (Fin n)) :
    tikhonovCGLSStabilizer K lam x₀ M y_delta =
      tikhonovDeblurringMinimizer K lam hlam y_delta := by
  let A := tikhonovAugmentedOp K lam
  let b := tikhonovAugmentedRHS y_delta
  obtain ⟨k, hk_le, hqk⟩ := A.exists_normalCGIter_q_eq_zero_of_finiteDimensional b x₀
  rw [finrank_euclideanSpace_fin] at hk_le
  have hkM : k ≤ M := le_trans hk_le hM
  have hst : A.normalCGIter b x₀ M = A.normalCGIter b x₀ k :=
    A.normalCGIter_eq_of_q_eq_zero b x₀ hqk hkM
  have hqM : (A.normalCGIter b x₀ M).q = 0 := hst ▸ hqk
  have hadj : A.adjoint (b - A (A.normalCGIter b x₀ M).x) = 0 := by
    rw [← A.normalCGIter_r_eq, ← A.normalCGIter_q_eq, hqM]
  have hls := (A.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero b
    (A.normalCGIter b x₀ M).x).mpr hadj
  have hmin : ∀ z : EuclideanSpace ℝ (Fin n),
      tikhonovDeblurringObjective K y_delta lam (tikhonovCGLSStabilizer K lam x₀ M y_delta) ≤
        tikhonovDeblurringObjective K y_delta lam z := fun z ↦ by
    have hsq : ‖A (A.normalCGIter b x₀ M).x - b‖ ^ 2 ≤ ‖A z - b‖ ^ 2 := by
      rw [norm_sub_rev (A _) b, norm_sub_rev (A z) b]
      exact pow_le_pow_left₀ (norm_nonneg _) (hls z) 2
    rw [norm_sq_tikhonovAugmentedOp_sub K hlam.le y_delta _,
      norm_sq_tikhonovAugmentedOp_sub K hlam.le y_delta z] at hsq
    rw [tikhonovCGLSStabilizer_def]
    exact (mul_le_mul_iff_right₀ zero_lt_two).mp hsq
  exact (existsUnique_forall_le_tikhonovDeblurringObjective K lam hlam y_delta).unique
    hmin fun z ↦ by
      rw [tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective,
        tikhonovDeblurringObjective_eq_half_tikhonovQuadObjective, tikhonovDeblurringMinimizer_def]
      exact mul_le_mul_of_nonneg_left
        (K.toContinuousLinearMap.isMinOn_tikhonovQuadObjective
          (mul_pos zero_lt_two hlam) y_delta (Set.mem_univ z)) (by norm_num)

/-- For `n ≤ M` and `1 / 8 < lam`, the `M`-step Tikhonov CGLS pre-processor
`tikhonovCGLSStabilizer K lam x₀ M` is a `δ`-stabilizer with constant `(2 * √(2λ))⁻¹ ∈ [0, 1)`. -/
theorem isDeltaStabilizer_tikhonovCGLSStabilizer_of_gt_one_eighth
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hlam_gt : (1 / 8 : ℝ) < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {M : ℕ} (hM : n ≤ M) :
    IsDeltaStabilizerWith X K δ (tikhonovCGLSStabilizer K lam x₀ M)
      ((2 * Real.sqrt (2 * lam))⁻¹) := by
  have heq : tikhonovCGLSStabilizer K lam x₀ M = tikhonovDeblurringMinimizer K lam hlam :=
    funext (tikhonovCGLSStabilizer_eq_tikhonovDeblurringMinimizer K lam hlam x₀ hM)
  rw [heq]
  exact isDeltaStabilizer_tikhonovDeblurringMinimizer_of_gt_one_eighth X K δ lam hlam hlam_gt

/-- For `n ≤ M` and `‖K‖ < 2λ`, the `M`-step Tikhonov CGLS pre-processor
`tikhonovCGLSStabilizer K lam x₀ M` is a `δ`-stabilizer with constant `‖K‖ / (2λ) ∈ [0, 1)`. -/
theorem isDeltaStabilizer_tikhonovCGLSStabilizer
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hK : ‖K.toContinuousLinearMap‖ < 2 * lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {M : ℕ} (hM : n ≤ M) :
    IsDeltaStabilizerWith X K δ (tikhonovCGLSStabilizer K lam x₀ M)
      (‖K.toContinuousLinearMap‖ / (2 * lam)) := by
  have heq : tikhonovCGLSStabilizer K lam x₀ M = tikhonovDeblurringMinimizer K lam hlam :=
    funext (tikhonovCGLSStabilizer_eq_tikhonovDeblurringMinimizer K lam hlam x₀ hM)
  rw [heq]
  exact isDeltaStabilizer_tikhonovDeblurringMinimizer X K δ lam hlam hK

/-- For any `0 < λ` with `1 / 8 < λ` (independently of `K` and `δ`), there exists an iteration
count `M` such that `tikhonovCGLSStabilizer K lam x₀ M` is a `δ`-stabilizer. -/
theorem exists_iter_isDeltaStabilizer_tikhonovCGLS
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hlam_gt : (1 / 8 : ℝ) < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ M : ℕ, IsDeltaStabilizer X K δ (tikhonovCGLSStabilizer K lam x₀ M) :=
  ⟨n, isDeltaStabilizer_iff.mpr
    ⟨_, isDeltaStabilizer_tikhonovCGLSStabilizer_of_gt_one_eighth X K δ lam hlam hlam_gt x₀ le_rfl⟩⟩

end TikhonovAndCGLS

end Papers.arxiv_2305_19774
