module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.Posterior

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Smoothed Total Variation Calculus and Almost-Everywhere Drift

Composite potentials, 2D hyperbolic-smoothing kernel calculus, and global and blockwise gradient
and almost-everywhere drift estimates for smoothed total variation Bayesian image deblurring on
`EuclideanSpace ℝ (Fin n × Fin n)`. Block Hessian bounds and higher derivatives live in
`SmoothedTVHessian.lean`.

## Main declarations

* `Papers.«arxiv-2409.09810».posteriorPotential`,
  `Papers.«arxiv-2409.09810».smoothedPosteriorPotential`: composite negative log-posterior
  potentials with continuity, uniform quadratic coercivity, Boltzmann density bridges, and
  pointwise convergence as `ε → 0⁺`.
* `Papers.«arxiv-2409.09810».smoothNormKernel`,
  `Papers.«arxiv-2409.09810».smoothNormHessianCLM`: 2D hyperbolic-smoothing kernel
  `w ↦ √(‖w‖² + ε)`, `ContDiff ℝ ⊤` smoothness, exact gradient and Hessian, symmetry, positive
  semidefiniteness, `(√ε)⁻¹` operator-norm bound, `O(ε⁻¹)` 3rd derivative / Hessian Lipschitz
  bound, and `O((ε √ε)⁻¹)` 4th derivative bound.
* `Papers.«arxiv-2409.09810».tvPriorAEGrad`: almost-everywhere TV prior gradient,
  `ae_forall_pixelDiffVec_ne_zero`, `ae_tendsto_gradient_smoothedPosteriorPotential`, uniform
  linear drift growth, dimension-independent block gradient bounds, and the blockwise discrepancy
  estimate (`\label{eq:pf_ref2}`).

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 3 (`\label{eq:approxTV}`,
  `\label{eq:smooth_pos_expl}`): smoothed TV prior and composite posterior potential.
* Appendix A.1 (`\label{eq:pf_ref2}`, lines 989–1005): nonsmooth a.e. TV drift and blockwise
  gradient smoothing error.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

private lemma norm_le_of_forall_abs_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ u : E, |⟪u, x⟫_ℝ| ≤ B * ‖u‖) :
    ‖x‖ ≤ B := by
  by_cases hx0 : x = 0
  · simp [hx0, hB]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hself := h x
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself hpos

private lemma opNorm_adjoint_pixelDiffCLM_le_two {n : ℕ} (α : Fin n × Fin n) :
    ‖(pixelDiffCLM α).adjoint‖ ≤ 2 := by
  rw [ContinuousLinearMap.adjoint.norm_map]; exact opNorm_pixelDiffCLM_le_two α

/-! ### Section 1: Composite Potentials (`posteriorPotential`, `smoothedPosteriorPotential`) -/

section CompositePotentials

/-- Composite negative log-posterior potential
`likelihoodPotential lam A y x + tvPriorPotential δ x`. -/
noncomputable def posteriorPotential {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) : ℝ :=
  likelihoodPotential lam A y x + tvPriorPotential δ x

/-- Unapplied defining formula for `posteriorPotential`. -/
theorem posteriorPotential_def {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    posteriorPotential lam δ A y =
      fun x ↦ likelihoodPotential lam A y x + tvPriorPotential δ x := by rfl

/-- Defining evaluation formula for `posteriorPotential`. -/
@[simp, grind =] theorem posteriorPotential_apply {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    posteriorPotential lam δ A y x = likelihoodPotential lam A y x + tvPriorPotential δ x := by rfl

/-- Nonnegativity of `posteriorPotential` when `0 ≤ lam` and `0 ≤ δ`. -/
theorem posteriorPotential_nonneg {n : ℕ} {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    0 ≤ posteriorPotential lam δ A y x :=
  add_nonneg (likelihoodPotential_nonneg hlam A y x) (tvPriorPotential_nonneg hδ x)

/-- Continuity of `posteriorPotential lam δ A y`. -/
theorem continuous_posteriorPotential {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    Continuous (posteriorPotential lam δ A y) := by
  rw [posteriorPotential_def]
  exact (continuous_likelihoodPotential lam A y).add (continuous_tvPriorPotential δ)

/-- Measurability of `posteriorPotential lam δ A y`. -/
theorem measurable_posteriorPotential {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    Measurable (posteriorPotential lam δ A y) :=
  (continuous_posteriorPotential lam δ A y).measurable

/-- Quadratic coercivity `(lam * c / 4) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 ≤ posteriorPotential`
under `0 ≤ lam`, `0 ≤ δ`, and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem posteriorPotential_ge_norm_sq {n m : ℕ} {hm : m ∣ n} {lam δ c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y x : GridSpace n) :
    (lam * c / 4) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 ≤ posteriorPotential lam δ A y x :=
  (likelihoodPotential_ge_norm_sq hlam hC y x).trans
    (le_add_of_nonneg_right (tvPriorPotential_nonneg hδ x))

/-- Existence of positive quadratic coercivity constants for `posteriorPotential` when `0 < lam`,
`0 ≤ δ`, and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem exists_quadratic_coercivity_posteriorPotential {n m : ℕ} {hm : m ∣ n} {lam δ c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y : GridSpace n) :
    ∃ c₀ > 0, ∃ C₀, ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ posteriorPotential lam δ A y x := by
  have hc : 0 < c := (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC |>.1
  exact ⟨lam * c / 4, by positivity, (lam / 2) * ‖y‖ ^ 2,
    fun x ↦ posteriorPotential_ge_norm_sq hlam.le hδ hC y x⟩

/-- Pointwise Boltzmann bridge `posteriorDensity` in terms of `posteriorPotential`. -/
theorem posteriorDensity_eq_ofReal_exp_neg_posteriorPotential {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    posteriorDensity lam δ A y x =
      ENNReal.ofReal (Real.exp (-posteriorPotential lam δ A y x)) := by
  rw [posteriorDensity_def, posteriorPotential_apply]; congr 2; ring

/-- Measure bridge expressing `posteriorMeasure` as a `normalizedDensityMeasure` of
`posteriorPotential`. -/
theorem posteriorMeasure_eq_normalizedDensityMeasure {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    posteriorMeasure lam δ A y =
      normalizedDensityMeasure volume
        (fun x ↦ ENNReal.ofReal (Real.exp (-posteriorPotential lam δ A y x))) := by
  rw [posteriorMeasure_def]
  congr 1; exact funext (posteriorDensity_eq_ofReal_exp_neg_posteriorPotential lam δ A y)

/-- Composite `ε`-smoothed negative log-posterior potential
`likelihoodPotential lam A y x + smoothedTVPotential δ ε x`. -/
noncomputable def smoothedPosteriorPotential {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) : ℝ :=
  likelihoodPotential lam A y x + smoothedTVPotential δ ε x

/-- Unapplied defining formula for `smoothedPosteriorPotential`. -/
theorem smoothedPosteriorPotential_def {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    smoothedPosteriorPotential lam δ ε A y =
      fun x ↦ likelihoodPotential lam A y x + smoothedTVPotential δ ε x := by rfl

/-- Defining evaluation formula for `smoothedPosteriorPotential`. -/
@[simp, grind =] theorem smoothedPosteriorPotential_apply {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    smoothedPosteriorPotential lam δ ε A y x =
      likelihoodPotential lam A y x + smoothedTVPotential δ ε x := by rfl

/-- Nonnegativity of `smoothedPosteriorPotential` when `0 ≤ lam` and `0 ≤ δ`. -/
theorem smoothedPosteriorPotential_nonneg {n : ℕ} {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (ε : ℝ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    0 ≤ smoothedPosteriorPotential lam δ ε A y x :=
  add_nonneg (likelihoodPotential_nonneg hlam A y x) (smoothedTVPotential_nonneg hδ ε x)

/-- At `ε = 0`, `smoothedPosteriorPotential` reduces to `posteriorPotential`. -/
theorem smoothedPosteriorPotential_zero {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    smoothedPosteriorPotential lam δ 0 A y x = posteriorPotential lam δ A y x := by
  rw [smoothedPosteriorPotential_apply, smoothedTVPotential_zero, posteriorPotential_apply]

/-- Continuity of `smoothedPosteriorPotential lam δ ε A y`. -/
theorem continuous_smoothedPosteriorPotential {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    Continuous (smoothedPosteriorPotential lam δ ε A y) := by
  rw [smoothedPosteriorPotential_def]
  exact (continuous_likelihoodPotential lam A y).add (continuous_smoothedTVPotential δ ε)

/-- Measurability of `smoothedPosteriorPotential lam δ ε A y`. -/
theorem measurable_smoothedPosteriorPotential {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    Measurable (smoothedPosteriorPotential lam δ ε A y) :=
  (continuous_smoothedPosteriorPotential lam δ ε A y).measurable

/-- Uniform quadratic coercivity `(lam * c / 4) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 ≤
smoothedPosteriorPotential lam δ ε A y x` for all `ε : ℝ` under `0 ≤ lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem smoothedPosteriorPotential_ge_norm_sq {n m : ℕ} {hm : m ∣ n} {lam δ c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (ε : ℝ) (y x : GridSpace n) :
    (lam * c / 4) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 ≤
      smoothedPosteriorPotential lam δ ε A y x :=
  (likelihoodPotential_ge_norm_sq hlam hC y x).trans
    (le_add_of_nonneg_right (smoothedTVPotential_nonneg hδ ε x))

/-- Uniform quadratic coercivity constants (independent of `ε`) for `smoothedPosteriorPotential`
when `0 < lam`, `0 ≤ δ`, and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem exists_uniform_quadratic_coercivity_smoothedPosteriorPotential {n m : ℕ} {hm : m ∣ n}
    {lam δ c : ℝ} {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y : GridSpace n) :
    ∃ c₀ > 0, ∃ C₀, ∀ ε x, c₀ * ‖x‖ ^ 2 - C₀ ≤ smoothedPosteriorPotential lam δ ε A y x := by
  have hc : 0 < c := (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC |>.1
  exact ⟨lam * c / 4, by positivity, (lam / 2) * ‖y‖ ^ 2,
    fun ε x ↦ smoothedPosteriorPotential_ge_norm_sq hlam.le hδ hC ε y x⟩

/-- Pointwise Boltzmann bridge `smoothedPosteriorDensity` in terms of
`smoothedPosteriorPotential`. -/
theorem smoothedPosteriorDensity_eq_ofReal_exp_neg_smoothedPosteriorPotential {n : ℕ}
    (lam δ ε : ℝ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    smoothedPosteriorDensity lam δ ε A y x =
      ENNReal.ofReal (Real.exp (-smoothedPosteriorPotential lam δ ε A y x)) := by
  rw [smoothedPosteriorDensity_def, smoothedPosteriorPotential_apply]; congr 2; ring

/-- Measure bridge expressing `smoothedPosteriorMeasure` as a `normalizedDensityMeasure` of
`smoothedPosteriorPotential`. -/
theorem smoothedPosteriorMeasure_eq_normalizedDensityMeasure {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    smoothedPosteriorMeasure lam δ ε A y =
      normalizedDensityMeasure volume
        (fun x ↦ ENNReal.ofReal (Real.exp (-smoothedPosteriorPotential lam δ ε A y x))) := by
  rw [smoothedPosteriorMeasure_def]
  congr 1
  exact funext (smoothedPosteriorDensity_eq_ofReal_exp_neg_smoothedPosteriorPotential lam δ ε A y)

/-- Pointwise convergence `smoothedPosteriorPotential lam δ ε A y x → posteriorPotential` as
`ε → 0⁺`. -/
theorem tendsto_smoothedPosteriorPotential_nhdsWithin_zero {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    Tendsto (fun ε ↦ smoothedPosteriorPotential lam δ ε A y x) (𝓝[>] 0)
      (𝓝 (posteriorPotential lam δ A y x)) := by
  simp_rw [smoothedPosteriorPotential_apply, posteriorPotential_apply]
  exact tendsto_const_nhds.add (tendsto_smoothedTVPotential_nhdsWithin_zero δ x)

end CompositePotentials

/-! ### Section 2: 2D Hyperbolic-Smoothing Kernel -/

section HyperbolicKernel

/-- 2D hyperbolic-smoothing kernel `ψ_ε(w) = √(‖w‖² + ε)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def smoothNormKernel (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖w‖ ^ 2 + ε)

/-- Defining formula for `smoothNormKernel`. -/
theorem smoothNormKernel_def (ε : ℝ) :
    smoothNormKernel ε = fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖w‖ ^ 2 + ε) := by rfl

/-- Evaluation formula for `smoothNormKernel`. -/
@[simp, grind =] theorem smoothNormKernel_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    smoothNormKernel ε w = Real.sqrt (‖w‖ ^ 2 + ε) := by rfl

/-- Lower bound `√ε ≤ smoothNormKernel ε w` for all `ε : ℝ`. -/
theorem sqrt_le_smoothNormKernel (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt ε ≤ smoothNormKernel ε w := by
  rw [smoothNormKernel_apply]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖w‖))

/-- Lower bound `‖w‖ ≤ smoothNormKernel ε w` for `0 ≤ ε`. -/
theorem norm_le_smoothNormKernel {ε : ℝ} (hε : 0 ≤ ε) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ≤ smoothNormKernel ε w := by
  rw [smoothNormKernel_apply]
  calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
    _ ≤ Real.sqrt (‖w‖ ^ 2 + ε) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)

/-- Strict positivity `0 < smoothNormKernel ε w` when `0 < ε`. -/
theorem smoothNormKernel_pos {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    0 < smoothNormKernel ε w := by
  rw [smoothNormKernel_apply]; positivity

/-- Smoothness `ContDiff ℝ ⊤` of `smoothNormKernel ε` for `0 < ε`. -/
theorem contDiff_smoothNormKernel {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (smoothNormKernel ε) := by
  rw [smoothNormKernel_def]
  exact ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun w ↦ by positivity

/-- Exact `HasGradientAt` formula for `smoothNormKernel ε` (`0 < ε`). -/
theorem hasGradientAt_smoothNormKernel {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (smoothNormKernel ε) ((smoothNormKernel ε w)⁻¹ • w) w := by
  rw [smoothNormKernel_def, hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + ε)
      (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const ε
  refine (hsq.sqrt (by positivity)).congr_fderiv ?_
  ext u
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, one_div]
  have hr : Real.sqrt (‖w‖ ^ 2 + ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hr]

/-- Exact gradient `∇ (smoothNormKernel ε) w = (smoothNormKernel ε w)⁻¹ • w` (`0 < ε`). -/
theorem gradient_smoothNormKernel {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (smoothNormKernel ε) w = (smoothNormKernel ε w)⁻¹ • w :=
  (hasGradientAt_smoothNormKernel hε w).gradient

/-- Global gradient norm bound `‖∇ (smoothNormKernel ε) w‖ ≤ 1` (`0 < ε`). -/
theorem norm_gradient_smoothNormKernel_le_one {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (smoothNormKernel ε) w‖ ≤ 1 := by
  have hr : 0 < smoothNormKernel ε w := smoothNormKernel_pos hε w
  rw [gradient_smoothNormKernel hε w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  calc (smoothNormKernel ε w)⁻¹ * ‖w‖
      ≤ (smoothNormKernel ε w)⁻¹ * smoothNormKernel ε w :=
        mul_le_mul_of_nonneg_left (norm_le_smoothNormKernel hε.le w) (inv_nonneg.mpr hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'

/-- Hessian continuous linear map of `smoothNormKernel ε` at `w`:
`u ↦ (√(‖w‖² + ε))⁻¹ • u - ((√(‖w‖² + ε)) ^ 3)⁻¹ * ⟪w, u⟫_ℝ • w`. -/
noncomputable def smoothNormHessianCLM (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (smoothNormKernel ε w)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    ((smoothNormKernel ε w) ^ 3)⁻¹ • (innerSL ℝ w).smulRight w

/-- Evaluation formula for `smoothNormHessianCLM`. -/
@[simp, grind =] theorem smoothNormHessianCLM_apply (ε : ℝ)
    (w u : EuclideanSpace ℝ (Fin 2)) :
    smoothNormHessianCLM ε w u =
      (smoothNormKernel ε w)⁻¹ • u - (((smoothNormKernel ε w) ^ 3)⁻¹ * ⟪w, u⟫_ℝ) • w := by
  rw [smoothNormHessianCLM, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_smul]

/-- Exact `HasFDerivAt` formula for `∇ (smoothNormKernel ε)` (`0 < ε`). -/
theorem hasFDerivAt_gradient_smoothNormKernel {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (∇ (smoothNormKernel ε)) (smoothNormHessianCLM ε w) w := by
  have heq : ∇ (smoothNormKernel ε) = fun z ↦ (smoothNormKernel ε z)⁻¹ • z :=
    funext (gradient_smoothNormKernel hε)
  rw [heq]
  have hr_pos : 0 < smoothNormKernel ε w := smoothNormKernel_pos hε w
  have hr_ne : smoothNormKernel ε w ≠ 0 := hr_pos.ne'
  have hrt : HasFDerivAt (smoothNormKernel ε)
      ((1 / (2 * smoothNormKernel ε w)) • (2 • innerSL ℝ w)) w := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + ε)
        (2 • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const ε
    simpa only [smoothNormKernel_def] using hsq.sqrt (by positivity)
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (smoothNormKernel ε z)⁻¹)
      (-((smoothNormKernel ε w) ^ 2)⁻¹ •
        ((1 / (2 * smoothNormKernel ε w)) • (2 • innerSL ℝ w))) w :=
    (hasDerivAt_inv hr_ne).comp_hasFDerivAt w hrt
  refine (hinv.fun_smul (hasFDerivAt_id w)).congr_fderiv ?_
  ext u i
  simp only [smoothNormHessianCLM_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, one_div, id_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  field_simp [hr_ne]; ring

/-- Exact Hessian formula `fderiv ℝ (∇ (smoothNormKernel ε)) w = smoothNormHessianCLM ε w`. -/
theorem fderiv_gradient_smoothNormKernel {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (∇ (smoothNormKernel ε)) w = smoothNormHessianCLM ε w :=
  (hasFDerivAt_gradient_smoothNormKernel hε w).fderiv

/-- Symmetry of `smoothNormHessianCLM ε w` (`0 < ε`). -/
theorem isSymmetric_smoothNormHessianCLM {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    (smoothNormHessianCLM ε w :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun z ↦
      ((contDiff_smoothNormKernel hε).differentiable (by simp)) z)
    (hasFDerivAt_gradient_smoothNormKernel hε w)

/-- Explicit inner-product symmetry `⟪u₁, H w u₂⟫_ℝ = ⟪H w u₁, u₂⟫_ℝ`. -/
theorem inner_smoothNormHessianCLM_comm {ε : ℝ} (hε : 0 < ε)
    (w u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪u₁, smoothNormHessianCLM ε w u₂⟫_ℝ = ⟪smoothNormHessianCLM ε w u₁, u₂⟫_ℝ :=
  ((isSymmetric_smoothNormHessianCLM hε w) u₁ u₂).symm

private lemma inner_smoothNormHessianCLM_eq {ε : ℝ} (hε : 0 < ε)
    (w u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, smoothNormHessianCLM ε w u⟫_ℝ =
      ((smoothNormKernel ε w) ^ 3)⁻¹ * ((‖w‖ ^ 2 + ε) * ‖u‖ ^ 2 - ⟪w, u⟫_ℝ ^ 2) := by
  have hr_ne : smoothNormKernel ε w ≠ 0 := (smoothNormKernel_pos hε w).ne'
  have hr_sq : smoothNormKernel ε w ^ 2 = ‖w‖ ^ 2 + ε := by
    rw [smoothNormKernel_apply, Real.sq_sqrt (by positivity)]
  rw [smoothNormHessianCLM_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u w, ← hr_sq]
  field_simp [hr_ne]

/-- Positive semidefiniteness `0 ≤ ⟪u, smoothNormHessianCLM ε w u⟫_ℝ` (`0 < ε`). -/
theorem inner_smoothNormHessianCLM_nonneg {ε : ℝ} (hε : 0 < ε)
    (w u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ⟪u, smoothNormHessianCLM ε w u⟫_ℝ := by
  have hr : 0 < smoothNormKernel ε w := smoothNormKernel_pos hε w
  rw [inner_smoothNormHessianCLM_eq hε]
  have hcs : ⟪w, u⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ⟪w, u⟫_ℝ ^ 2 = |⟪w, u⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖w‖ * ‖u‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm w u)
      _ = ‖w‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3)) (by nlinarith [sq_nonneg ‖u‖, hε.le])

/-- Sharp quadratic upper bound `⟪u, smoothNormHessianCLM ε w u⟫_ℝ ≤ (√ε)⁻¹ * ‖u‖²` (`0 < ε`). -/
theorem inner_smoothNormHessianCLM_le {ε : ℝ} (hε : 0 < ε) (w u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, smoothNormHessianCLM ε w u⟫_ℝ ≤ (Real.sqrt ε)⁻¹ * ‖u‖ ^ 2 := by
  have hr : 0 < smoothNormKernel ε w := smoothNormKernel_pos hε w
  rw [smoothNormHessianCLM_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hsub : 0 ≤ ((smoothNormKernel ε w) ^ 3)⁻¹ * ⟪w, u⟫_ℝ * ⟪u, w⟫_ℝ := by
    rw [real_inner_comm w u, mul_assoc, ← sq]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3)) (sq_nonneg _)
  have hlead : (smoothNormKernel ε w)⁻¹ * ‖u‖ ^ 2 ≤ (Real.sqrt ε)⁻¹ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hε) (sqrt_le_smoothNormKernel ε w))
      (sq_nonneg _)
  linarith

/-- Operator norm bound `‖smoothNormHessianCLM ε w u‖ ≤ (smoothNormKernel ε w)⁻¹ * ‖u‖`
(`0 < ε`). -/
theorem norm_smoothNormHessianCLM_apply_le {ε : ℝ} (hε : 0 < ε)
    (w u : EuclideanSpace ℝ (Fin 2)) :
    ‖smoothNormHessianCLM ε w u‖ ≤ (smoothNormKernel ε w)⁻¹ * ‖u‖ := by
  have hr_pos : 0 < smoothNormKernel ε w := smoothNormKernel_pos hε w
  have hr_ne : smoothNormKernel ε w ≠ 0 := hr_pos.ne'
  have hr_sq : smoothNormKernel ε w ^ 2 = ‖w‖ ^ 2 + ε := by
    rw [smoothNormKernel_apply, Real.sq_sqrt (by positivity)]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hr_pos.le) (norm_nonneg u))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, smoothNormHessianCLM_apply]
  have hid :
      ⟪(smoothNormKernel ε w)⁻¹ • u - (((smoothNormKernel ε w) ^ 3)⁻¹ * ⟪w, u⟫_ℝ) • w,
        (smoothNormKernel ε w)⁻¹ • u - (((smoothNormKernel ε w) ^ 3)⁻¹ * ⟪w, u⟫_ℝ) • w⟫_ℝ =
      (smoothNormKernel ε w)⁻¹ ^ 2 * ‖u‖ ^ 2 -
        ((smoothNormKernel ε w) ^ 6)⁻¹ * ⟪w, u⟫_ℝ ^ 2 * (‖w‖ ^ 2 + 2 * ε) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm u w, conj_trivial]
    have hdiff : 2 * (smoothNormKernel ε w) ^ 2 - ‖w‖ ^ 2 = ‖w‖ ^ 2 + 2 * ε := by
      rw [hr_sq]; ring
    rw [← hdiff]; field_simp [hr_ne]; ring
  rw [hid]
  have hdrop : 0 ≤ ((smoothNormKernel ε w) ^ 6)⁻¹ * ⟪w, u⟫_ℝ ^ 2 * (‖w‖ ^ 2 + 2 * ε) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr_pos.le 6)) (sq_nonneg _)) (by positivity)
  linarith

/-- Sharp operator norm bound `‖smoothNormHessianCLM ε w‖ ≤ (√ε)⁻¹` (`0 < ε`). -/
theorem opNorm_smoothNormHessianCLM_le {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖smoothNormHessianCLM ε w‖ ≤ (Real.sqrt ε)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  exact (norm_smoothNormHessianCLM_apply_le hε w u).trans <| mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hε) (sqrt_le_smoothNormKernel ε w)) (norm_nonneg u)

private lemma smoothNormKernel_eq_scale {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) :
    smoothNormKernel ε w =
      Real.sqrt ε • (1 + ‖(Real.sqrt ε)⁻¹ • w‖ ^ 2) ^ (1 / (2 : ℝ)) := by
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hs_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  rw [smoothNormKernel_apply, smul_eq_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hε.le,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
  congr 1; field_simp [hs_pos.ne']; rw [hs_sq]; ring

/-- Uniform `ε`-scaled `k`-th Fréchet derivative bound (`k ≥ 1`) for `smoothNormKernel ε` via
rescaling `TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le`:
`∃ C ≥ 0, ∀ ε > 0, ∀ w, ‖iteratedFDeriv ℝ k (smoothNormKernel ε) w‖ ≤ C / (√ε) ^ (k - 1)`. -/
theorem exists_norm_iteratedFDeriv_smoothNormKernel_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ k (smoothNormKernel ε) w‖ ≤ C / (Real.sqrt ε) ^ (k - 1) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le
    (E := EuclideanSpace ℝ (Fin 2)) (1 / (2 : ℝ)) k
  refine ⟨max C₀ 0, le_max_right _ _, fun {ε} hε w ↦ ?_⟩
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ (1 / (2 : ℝ))
  have hg_cd : ContDiff ℝ k g :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun z ↦ by positivity
  have hcomp : smoothNormKernel ε = fun z ↦ s • g (s⁻¹ • z) :=
    funext fun z ↦ smoothNormKernel_eq_scale hε z
  have hscaled_cd : ContDiffAt ℝ k (fun z ↦ g (s⁻¹ • z)) w :=
    (hg_cd.comp (contDiff_const_smul s⁻¹)).contDiffAt
  rw [hcomp, iteratedFDeriv_const_smul_apply' (f := fun z ↦ g (s⁻¹ • z)) hscaled_cd,
    iteratedFDeriv_comp_const_smul s⁻¹ hg_cd, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
    Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
  have hexp : (1 / (2 : ℝ)) - (k : ℝ) / 2 ≤ 0 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbr_le : (1 + ‖s⁻¹ • w‖ ^ 2) ^ (1 / (2 : ℝ) - (k : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖s⁻¹ • w‖]) hexp
  have hg_le : ‖iteratedFDeriv ℝ k g (s⁻¹ • w)‖ ≤ max C₀ 0 :=
    (hC₀ (s⁻¹ • w)).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans <|
        (mul_le_mul_of_nonneg_left hbr_le (le_max_right _ _)).trans_eq (mul_one _)
  have hscale : s * (s⁻¹ ^ k * max C₀ 0) = max C₀ 0 / s ^ (k - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', inv_pow]; field_simp [hs_pos.ne']
  calc s * (s⁻¹ ^ k * ‖iteratedFDeriv ℝ k g (s⁻¹ • w)‖)
      ≤ s * (s⁻¹ ^ k * max C₀ 0) := by gcongr
    _ = max C₀ 0 / s ^ (k - 1) := hscale

/-- Global 3rd Fréchet derivative bound `‖iteratedFDeriv ℝ 3 (smoothNormKernel ε) w‖ ≤ C₃ / ε`
for all `ε > 0` and `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_norm_iteratedFDeriv_three_smoothNormKernel_le :
    ∃ C₃ ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ 3 (smoothNormKernel ε) w‖ ≤ C₃ / ε := by
  obtain ⟨C₃, hC₃, h⟩ := exists_norm_iteratedFDeriv_smoothNormKernel_le 3 (by decide)
  exact ⟨C₃, hC₃, fun {ε} hε w ↦ by simpa [Real.sq_sqrt hε.le] using h hε w⟩

/-- Global 4th Fréchet derivative bound
`‖iteratedFDeriv ℝ 4 (smoothNormKernel ε) w‖ ≤ C₄ / (ε * √ε)` for all `ε > 0` and `w`. -/
theorem exists_norm_iteratedFDeriv_four_smoothNormKernel_le :
    ∃ C₄ ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ 4 (smoothNormKernel ε) w‖ ≤ C₄ / (ε * Real.sqrt ε) := by
  obtain ⟨C₄, hC₄, h⟩ := exists_norm_iteratedFDeriv_smoothNormKernel_le 4 (by decide)
  refine ⟨C₄, hC₄, fun {ε} hε w ↦ ?_⟩
  have hpow : Real.sqrt ε ^ (4 - 1) = ε * Real.sqrt ε := by
    rw [show (4 - 1 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt hε.le]
  simpa [hpow] using h hε w

private lemma norm_fderiv_fderiv_gradient_eq_iteratedFDeriv_three {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (w : E) :
    ‖fderiv ℝ (fderiv ℝ (∇ f)) w‖ = ‖iteratedFDeriv ℝ 3 f w‖ := by
  let Φ := ((InnerProductSpace.toDual ℝ E).symm : StrongDual ℝ E ≃ₗᵢ[ℝ] E)
  have hgrad : ∇ f = ⇑Φ ∘ fderiv ℝ f := rfl
  rw [← norm_iteratedFDeriv_one (fderiv ℝ (∇ f)), norm_iteratedFDeriv_fderiv, hgrad,
    Φ.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]

/-- Global Lipschitz bound on the Hessian of `smoothNormKernel ε`:
`∃ C₃ ≥ 0, ∀ ε > 0, ∀ w₁ w₂, ‖smoothNormHessianCLM ε w₁ - smoothNormHessianCLM ε w₂‖ ≤
  (C₃ / ε) * ‖w₁ - w₂‖`. -/
theorem exists_lipschitz_smoothNormHessianCLM :
    ∃ C₃ ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      ‖smoothNormHessianCLM ε w₁ - smoothNormHessianCLM ε w₂‖ ≤ (C₃ / ε) * ‖w₁ - w₂‖ := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_iteratedFDeriv_three_smoothNormKernel_le
  refine ⟨C₃, hC₃, fun {ε} hε w₁ w₂ ↦ ?_⟩
  have hcd : ContDiff ℝ 3 (∇ (smoothNormKernel ε)) :=
    (contDiff_smoothNormKernel hε).gradient_right le_top
  have hdiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      DifferentiableAt ℝ (fderiv ℝ (∇ (smoothNormKernel ε))) z := fun z _ ↦
    (hcd.fderiv_right (m := (1 : ℕ)) (by decide)).differentiable one_ne_zero z
  have hbound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖fderiv ℝ (fderiv ℝ (∇ (smoothNormKernel ε))) z‖ ≤ C₃ / ε := fun z _ ↦ by
    rw [norm_fderiv_fderiv_gradient_eq_iteratedFDeriv_three]; exact h3 hε z
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Set.mem_univ w₂) (Set.mem_univ w₁)
  simpa only [fderiv_gradient_smoothNormKernel hε] using hmv

end HyperbolicKernel

/-! ### Section 3: Smoothness, Gradients, and A.E. Nonsmooth Drift -/

section SmoothAndAEDrift

private lemma smoothedTVPotential_eq_mul_sum {n : ℕ} (δ ε : ℝ) :
    (smoothedTVPotential δ ε : GridSpace n → ℝ) =
      fun x ↦ δ * ∑ α : Fin n × Fin n, smoothNormKernel ε (pixelDiffCLM α x) := by
  ext x; rw [smoothedTVPotential_def]; simp only [smoothNormKernel_apply, pixelDiffVec_def]

/-- Smoothness `ContDiff ℝ ⊤` of `smoothedTVPotential δ ε` (`0 < ε`). -/
theorem contDiff_smoothedTVPotential {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (smoothedTVPotential δ ε : GridSpace n → ℝ) := by
  rw [smoothedTVPotential_eq_mul_sum]
  exact contDiff_const.mul (ContDiff.sum fun α _ ↦
    (contDiff_smoothNormKernel hε).comp (pixelDiffCLM α).contDiff)

/-- Smoothness `ContDiff ℝ ⊤` of `smoothedPosteriorPotential lam δ ε A y` (`0 < ε`). -/
theorem contDiff_smoothedPosteriorPotential {n : ℕ} (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    ContDiff ℝ ⊤ (smoothedPosteriorPotential lam δ ε A y) := by
  rw [smoothedPosteriorPotential_def]
  exact (contDiff_likelihoodPotential lam A y).add (contDiff_smoothedTVPotential δ hε)

/-- Exact `HasGradientAt` formula for `smoothedTVPotential δ ε` (`0 < ε`). -/
theorem hasGradientAt_smoothedTVPotential {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : GridSpace n) :
    HasGradientAt (smoothedTVPotential δ ε)
      (δ • ∑ α : Fin n × Fin n,
        (smoothNormKernel ε (pixelDiffVec α x))⁻¹ •
          (pixelDiffCLM α).adjoint (pixelDiffVec α x)) x := by
  rw [smoothedTVPotential_eq_mul_sum, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ α : Fin n × Fin n,
      HasFDerivAt (fun z ↦ smoothNormKernel ε (pixelDiffCLM α z))
        (InnerProductSpace.toDual ℝ (GridSpace n)
          ((smoothNormKernel ε (pixelDiffVec α x))⁻¹ •
            (pixelDiffCLM α).adjoint (pixelDiffVec α x))) x := fun α ↦ by
    refine ((hasGradientAt_smoothNormKernel hε (pixelDiffCLM α x)).hasFDerivAt.comp x
      (pixelDiffCLM α).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, pixelDiffVec_def, ContinuousLinearMap.adjoint_inner_left]
  refine ((HasFDerivAt.fun_sum fun α _ ↦ hterm α).const_mul δ).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, sum_inner, Finset.mul_sum]

/-- Exact gradient of `smoothedTVPotential δ ε` (`0 < ε`). -/
theorem gradient_smoothedTVPotential {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : GridSpace n) :
    ∇ (smoothedTVPotential δ ε) x =
      δ • ∑ α : Fin n × Fin n,
        (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
          (pixelDiffCLM α).adjoint (pixelDiffVec α x) :=
  (hasGradientAt_smoothedTVPotential δ hε x).gradient

/-- Exact gradient of `smoothedPosteriorPotential lam δ ε A y` (`0 < ε`). -/
theorem gradient_smoothedPosteriorPotential {n : ℕ} (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    ∇ (smoothedPosteriorPotential lam δ ε A y) x =
      ∇ (likelihoodPotential lam A y) x + ∇ (smoothedTVPotential δ ε) x := by
  rw [smoothedPosteriorPotential_def]
  exact TauCeti.gradient_add
    (((contDiff_likelihoodPotential lam A y).differentiable (by simp)) x)
    (((contDiff_smoothedTVPotential δ hε).differentiable (by simp)) x)

private lemma abs_inner_smoothKernelGrad_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) (α : Fin n × Fin n)
    (x u : GridSpace n) :
    |⟪(Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
        (pixelDiffCLM α).adjoint (pixelDiffVec α x), u⟫_ℝ| ≤ ‖pixelDiffVec α u‖ := by
  have hr : 0 < smoothNormKernel ε (pixelDiffVec α x) := smoothNormKernel_pos hε _
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ← pixelDiffVec_def,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ * |⟪pixelDiffVec α x, pixelDiffVec α u⟫_ℝ|
      ≤ (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ * (‖pixelDiffVec α x‖ * ‖pixelDiffVec α u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ((smoothNormKernel ε (pixelDiffVec α x))⁻¹ * ‖pixelDiffVec α x‖) * ‖pixelDiffVec α u‖ := by
        rw [smoothNormKernel_apply, mul_assoc]
    _ ≤ 1 * ‖pixelDiffVec α u‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (norm_le_smoothNormKernel hε.le _)
          (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
    _ = ‖pixelDiffVec α u‖ := one_mul _

/-- Global gradient norm bound `‖∇ (smoothedTVPotential δ ε) x‖ ≤ 2 * √2 * n * |δ|` (`0 < ε`). -/
theorem norm_gradient_smoothedTVPotential_le {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : GridSpace n) :
    ‖∇ (smoothedTVPotential δ ε) x‖ ≤ 2 * Real.sqrt 2 * n * |δ| := by
  refine norm_le_of_forall_abs_inner_le (by positivity) fun u ↦ ?_
  rw [real_inner_comm, gradient_smoothedTVPotential δ hε x, real_inner_smul_left, sum_inner,
    abs_mul]
  have hsum : |∑ α : Fin n × Fin n,
      ⟪(Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
        (pixelDiffCLM α).adjoint (pixelDiffVec α x), u⟫_ℝ| ≤ 2 * Real.sqrt 2 * n * ‖u‖ := by
    calc |∑ α : Fin n × Fin n, _|
        ≤ ∑ α : Fin n × Fin n, |⟪(Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
            (pixelDiffCLM α).adjoint (pixelDiffVec α x), u⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin n × Fin n, ‖pixelDiffVec α u‖ :=
          Finset.sum_le_sum fun α _ ↦ abs_inner_smoothKernelGrad_le hε α x u
      _ = discreteTV u := (discreteTV_def u).symm
      _ ≤ 2 * Real.sqrt 2 * n * ‖u‖ := discreteTV_le_mul_norm u
  calc |δ| * |∑ α : Fin n × Fin n, _|
      ≤ |δ| * (2 * Real.sqrt 2 * n * ‖u‖) := mul_le_mul_of_nonneg_left hsum (abs_nonneg δ)
    _ = 2 * Real.sqrt 2 * n * |δ| * ‖u‖ := by ring

/-- Uniform linear growth bound `‖∇ (smoothedPosteriorPotential lam δ ε A y) x‖ ≤ L₀ * (1 + ‖x‖)`
valid for every `ε > 0`, with `L₀` independent of `ε`. -/
theorem exists_uniform_linear_growth_gradient_smoothedPosteriorPotential {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    ∃ L₀ ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ x,
      ‖∇ (smoothedPosteriorPotential lam δ ε A y) x‖ ≤ L₀ * (1 + ‖x‖) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let Lt := Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ
  refine ⟨|lam| * ‖Lt‖ * (‖L‖ + ‖y‖) + 2 * Real.sqrt 2 * n * |δ|, by positivity, fun {ε} hε x ↦ ?_⟩
  rw [gradient_smoothedPosteriorPotential lam δ hε A y x]
  have hlike : ‖∇ (likelihoodPotential lam A y) x‖ ≤ |lam| * ‖Lt‖ * (‖L‖ + ‖y‖) * (1 + ‖x‖) := by
    rw [gradient_likelihoodPotential, norm_smul, Real.norm_eq_abs]
    have hAx : ‖L x - y‖ ≤ (‖L‖ + ‖y‖) * (1 + ‖x‖) := by
      calc ‖L x - y‖ ≤ ‖L x‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ ‖L‖ * ‖x‖ + ‖y‖ := add_le_add_left (L.le_opNorm x) _
        _ ≤ (‖L‖ + ‖y‖) * (1 + ‖x‖) := by nlinarith [norm_nonneg L, norm_nonneg y, norm_nonneg x]
    calc |lam| * ‖Lt (L x - y)‖
        ≤ |lam| * (‖Lt‖ * ‖L x - y‖) := mul_le_mul_of_nonneg_left (Lt.le_opNorm _) (abs_nonneg lam)
      _ ≤ |lam| * (‖Lt‖ * ((‖L‖ + ‖y‖) * (1 + ‖x‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAx (norm_nonneg _)) (abs_nonneg lam)
      _ = |lam| * ‖Lt‖ * (‖L‖ + ‖y‖) * (1 + ‖x‖) := by ring
  have htv1 : 2 * Real.sqrt 2 * n * |δ| ≤ 2 * Real.sqrt 2 * n * |δ| * (1 + ‖x‖) :=
    le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x])
  exact (norm_add_le _ _).trans ((add_le_add hlike
    ((norm_gradient_smoothedTVPotential_le δ hε x).trans htv1)).trans_eq (by ring))

/-- If `α ∉ blockActivePixels hm j`, then `pixelDiffCLM α` vanishes on `embedImageBlock hm j u`. -/
theorem pixelDiffCLM_embedImageBlock_eq_zero_of_notMem {n m : ℕ} (hm : m ∣ n)
    {j : Fin (n / m) × Fin (n / m)} {α : Fin n × Fin n} (hα : α ∉ blockActivePixels hm j)
    (u : GridSpace m) : pixelDiffCLM α (embedImageBlock hm j u) = 0 := by
  rw [mem_blockActivePixels, not_or, not_ne_iff, not_ne_iff] at hα
  have hdot : ∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ,
      imageBlock hm j (WithLp.toLp 2 (M α)) = 0 → (M *ᵥ (embedImageBlock hm j u).ofLp) α = 0 :=
    fun M hM ↦ by
      have hin : (M *ᵥ (embedImageBlock hm j u).ofLp) α =
          ⟪WithLp.toLp 2 (M α), embedImageBlock hm j u⟫_ℝ := by
        simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hin, inner_embedImageBlock_right, hM, inner_zero_left]
  ext k; fin_cases k
  · exact (pixelDiffCLM_apply_zero α _).trans (hdot (vertDiff n) hα.1)
  · exact (pixelDiffCLM_apply_one α _).trans (hdot (horizDiff n) hα.2)

/-- If `α ∉ blockActivePixels hm j`, then block `j` of `(pixelDiffCLM α).adjoint w` vanishes. -/
theorem imageBlock_adjoint_pixelDiffCLM_eq_zero_of_notMem {n m : ℕ} (hm : m ∣ n)
    {j : Fin (n / m) × Fin (n / m)} {α : Fin n × Fin n} (hα : α ∉ blockActivePixels hm j)
    (w : EuclideanSpace ℝ (Fin 2)) :
    imageBlock hm j ((pixelDiffCLM α).adjoint w) = 0 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_zero_right, ← inner_embedImageBlock_left, ContinuousLinearMap.adjoint_inner_right,
    pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm hα u, inner_zero_left]

/-- Block-projected gradient of `smoothedTVPotential δ ε` restricts to `blockActivePixels hm j`. -/
theorem imageBlock_gradient_smoothedTVPotential {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (j : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    imageBlock hm j (∇ (smoothedTVPotential δ ε) x) =
      δ • ∑ α ∈ blockActivePixels hm j,
        (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
          imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x)) := by
  rw [gradient_smoothedTVPotential δ hε x, map_smul, map_sum]
  congr 1
  simp only [map_smul]
  symm
  refine Finset.sum_subset (Finset.subset_univ (blockActivePixels hm j)) fun α _ hα ↦ ?_
  rw [imageBlock_adjoint_pixelDiffCLM_eq_zero_of_notMem hm hα, smul_zero]

/-- Sharp dimension-independent block gradient bound
`‖imageBlock hm j (∇ (smoothedTVPotential δ ε) x)‖ ≤ 2 * √2 * (m + 2) * |δ|` (`0 < ε`). -/
theorem norm_imageBlock_gradient_smoothedTVPotential_le {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (j : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    ‖imageBlock hm j (∇ (smoothedTVPotential δ ε) x)‖ ≤ 2 * Real.sqrt 2 * (m + 2 : ℝ) * |δ| := by
  refine norm_le_of_forall_abs_inner_le (by positivity) fun u ↦ ?_
  rw [real_inner_comm, imageBlock_gradient_smoothedTVPotential hm δ hε j x, real_inner_smul_left,
    sum_inner, abs_mul]
  have hterm : ∀ α ∈ blockActivePixels hm j,
      |⟪(Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
          imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x)), u⟫_ℝ| ≤
        ‖pixelDiffVec α (embedImageBlock hm j u)‖ := fun α _ ↦ by
    rw [real_inner_smul_left, ← inner_embedImageBlock_right, ← real_inner_smul_left]
    simpa [real_inner_comm] using abs_inner_smoothKernelGrad_le hε α x (embedImageBlock hm j u)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (blockActivePixels hm j)
    (fun _ ↦ (1 : ℝ)) (fun α ↦ ‖pixelDiffVec α (embedImageBlock hm j u)‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ α ∈ blockActivePixels hm j, ‖pixelDiffVec α (embedImageBlock hm j u)‖ ^ 2 ≤
      8 * ‖u‖ ^ 2 := by
    calc ∑ α ∈ blockActivePixels hm j, ‖pixelDiffVec α (embedImageBlock hm j u)‖ ^ 2
        ≤ ∑ α : Fin n × Fin n, ‖pixelDiffVec α (embedImageBlock hm j u)‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ ≤ 8 * ‖embedImageBlock hm j u‖ ^ 2 := sum_norm_pixelDiffVec_sq_le _
      _ = 8 * ‖u‖ ^ 2 := by rw [norm_embedImageBlock]
  have hcard : ((blockActivePixels hm j).card : ℝ) ≤ (m + 2 : ℝ) ^ 2 := by
    exact_mod_cast (card_blockActivePixels_le hm j).trans_eq (by ring)
  have hsum : |∑ α ∈ blockActivePixels hm j,
      ⟪(Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
        imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x)), u⟫_ℝ| ≤
      2 * Real.sqrt 2 * (m + 2 : ℝ) * ‖u‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp ?_
    calc (∑ α ∈ blockActivePixels hm j, ‖pixelDiffVec α (embedImageBlock hm j u)‖) ^ 2
        ≤ ((blockActivePixels hm j).card : ℝ) *
            ∑ α ∈ blockActivePixels hm j, ‖pixelDiffVec α (embedImageBlock hm j u)‖ ^ 2 := hcs
      _ ≤ (m + 2 : ℝ) ^ 2 * (8 * ‖u‖ ^ 2) :=
          mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * Real.sqrt 2 * (m + 2 : ℝ) * ‖u‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  calc |δ| * |∑ α ∈ blockActivePixels hm j, _|
      ≤ |δ| * (2 * Real.sqrt 2 * (m + 2 : ℝ) * ‖u‖) := mul_le_mul_of_nonneg_left hsum (abs_nonneg δ)
    _ = 2 * Real.sqrt 2 * (m + 2 : ℝ) * |δ| * ‖u‖ := by ring

/-- Polynomial-form dimension-independent block gradient bound
`‖imageBlock hm j (∇ (smoothedTVPotential δ ε) x)‖ ≤ 2 * |δ| * (m + 2 : ℝ) ^ 2` (`0 < ε`). -/
theorem norm_imageBlock_gradient_smoothedTVPotential_le_sq {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (j : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    ‖imageBlock hm j (∇ (smoothedTVPotential δ ε) x)‖ ≤ 2 * |δ| * (m + 2 : ℝ) ^ 2 := by
  have hsqrt : Real.sqrt 2 ≤ (m + 2 : ℝ) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg 2) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc ‖imageBlock hm j (∇ (smoothedTVPotential δ ε) x)‖
      ≤ 2 * Real.sqrt 2 * (m + 2 : ℝ) * |δ| :=
        norm_imageBlock_gradient_smoothedTVPotential_le hm δ hε j x
    _ ≤ 2 * (m + 2 : ℝ) * (m + 2 : ℝ) * |δ| := by gcongr
    _ = 2 * |δ| * (m + 2 : ℝ) ^ 2 := by ring

/-- Almost-everywhere gradient of the nonsmooth TV prior `tvPriorPotential δ`. -/
noncomputable def tvPriorAEGrad {n : ℕ} (δ : ℝ) (x : GridSpace n) : GridSpace n :=
  δ • ∑ α : Fin n × Fin n,
    if pixelDiffVec α x = 0 then 0
    else ‖pixelDiffVec α x‖⁻¹ • (pixelDiffCLM α).adjoint (pixelDiffVec α x)

/-- Unapplied defining formula for `tvPriorAEGrad`. -/
theorem tvPriorAEGrad_def {n : ℕ} (δ : ℝ) :
    tvPriorAEGrad δ = fun x : GridSpace n ↦
      δ • ∑ α : Fin n × Fin n,
        if pixelDiffVec α x = 0 then 0
        else ‖pixelDiffVec α x‖⁻¹ • (pixelDiffCLM α).adjoint (pixelDiffVec α x) := by rfl

/-- Evaluation formula for `tvPriorAEGrad`. -/
@[simp, grind =] theorem tvPriorAEGrad_apply {n : ℕ} (δ : ℝ) (x : GridSpace n) :
    tvPriorAEGrad δ x =
      δ • ∑ α : Fin n × Fin n,
        if pixelDiffVec α x = 0 then 0
        else ‖pixelDiffVec α x‖⁻¹ • (pixelDiffCLM α).adjoint (pixelDiffVec α x) := by rfl

/-- Almost everywhere with respect to Lebesgue measure `volume`, every finite-difference vector
`pixelDiffVec α x` is nonzero. -/
theorem ae_forall_pixelDiffVec_ne_zero (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure (GridSpace n)), ∀ α : Fin n × Fin n, pixelDiffVec α x ≠ 0 := by
  rw [ae_all_iff]
  intro α
  let S : Submodule ℝ (GridSpace n) := LinearMap.ker (pixelDiffCLM α).toLinearMap
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single α (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hmem
    rw [pixelDiffCLM_apply_zero, Matrix.mulVec, dotProduct] at h0
    simp [vertDiff_apply, finDiff1D_apply] at h0
  have hzero : volume (S : Set (GridSpace n)) = 0 := Measure.addHaar_submodule volume S hS_ne_top
  rw [ae_iff]
  convert hzero using 2
  ext x; simp [S, LinearMap.mem_ker, pixelDiffVec_def]

/-- Almost everywhere with respect to `volume`, `∇ (smoothedPosteriorPotential lam δ (ε_seq k) A y)
x` converges to `∇ (likelihoodPotential lam A y) x + tvPriorAEGrad δ x` for any `ε_seq → 0⁺`. -/
theorem ae_tendsto_gradient_smoothedPosteriorPotential {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n)
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε_seq k) (hε_lim : Tendsto ε_seq atTop (𝓝 0)) :
    ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ ∇ (smoothedPosteriorPotential lam δ (ε_seq k) A y) x) atTop
        (𝓝 (∇ (likelihoodPotential lam A y) x + tvPriorAEGrad δ x)) := by
  filter_upwards [ae_forall_pixelDiffVec_ne_zero n] with x hx
  have htv : Tendsto (fun k ↦ ∇ (smoothedTVPotential δ (ε_seq k)) x) atTop
      (𝓝 (tvPriorAEGrad δ x)) := by
    simp_rw [gradient_smoothedTVPotential δ (hε_pos _), tvPriorAEGrad_apply]
    refine Tendsto.const_smul (tendsto_finsetSum Finset.univ fun α _ ↦ ?_) δ
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hx α))]
    have harg : Tendsto (fun k ↦ ‖pixelDiffVec α x‖ ^ 2 + ε_seq k) atTop
        (𝓝 (‖pixelDiffVec α x‖ ^ 2 + 0)) := tendsto_const_nhds.add hε_lim
    rw [add_zero] at harg
    have hrad : Tendsto (fun k ↦ Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε_seq k)) atTop
        (𝓝 ‖pixelDiffVec α x‖) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using harg.sqrt
    exact (hrad.inv₀ (norm_ne_zero_iff.mpr (hx α))).smul_const _
  simp_rw [gradient_smoothedPosteriorPotential lam δ (hε_pos _)]
  exact tendsto_const_nhds.add htv

/-- Measurability of `tvPriorAEGrad δ`. -/
theorem measurable_tvPriorAEGrad {n : ℕ} (δ : ℝ) :
    Measurable (tvPriorAEGrad δ : GridSpace n → GridSpace n) := by
  classical
  rw [tvPriorAEGrad_def]
  refine Measurable.const_smul (Finset.measurable_sum _ fun α _ ↦ ?_) δ
  have hdiff_meas : Measurable (pixelDiffVec α) := by
    have hfun : pixelDiffVec (n := n) α = fun x ↦ pixelDiffCLM α x := funext (pixelDiffVec_def α)
    rw [hfun]; exact (pixelDiffCLM α).continuous.measurable
  refine Measurable.ite (measurableSet_eq_fun hdiff_meas measurable_const) measurable_const ?_
  exact hdiff_meas.norm.inv.smul ((pixelDiffCLM α).adjoint.continuous.measurable.comp hdiff_meas)

/-- Blockwise smoothing discrepancy bound (`\label{eq:pf_ref2}`): at every `x` with all
`pixelDiffVec α x ≠ 0` (hence `volume`-a.e.), for `0 ≤ δ` and `0 < ε`,
`‖imageBlock hm j (∇ (smoothedPosteriorPotential lam δ ε A y) x -
  (∇ (likelihoodPotential lam A y) x + tvPriorAEGrad δ x))‖ ≤
  2 * δ * ∑ α ∈ blockActivePixels hm j, (1 - ‖pixelDiffVec α x‖ / √(‖pixelDiffVec α x‖² + ε))`. -/
theorem norm_imageBlock_gradient_smoothedPosteriorPotential_sub_le {n m : ℕ} (hm : m ∣ n)
    {lam δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n)
    (j : Fin (n / m) × Fin (n / m)) {x : GridSpace n}
    (hx : ∀ α : Fin n × Fin n, pixelDiffVec α x ≠ 0) :
    ‖imageBlock hm j
        (∇ (smoothedPosteriorPotential lam δ ε A y) x -
          (∇ (likelihoodPotential lam A y) x + tvPriorAEGrad δ x))‖ ≤
      2 * δ * ∑ α ∈ blockActivePixels hm j,
        (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)) := by
  rw [gradient_smoothedPosteriorPotential lam δ hε A y x, add_sub_add_left_eq_sub, map_sub]
  have hgrad_ae : imageBlock hm j (tvPriorAEGrad δ x) =
      δ • ∑ α ∈ blockActivePixels hm j,
        ‖pixelDiffVec α x‖⁻¹ • imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x)) := by
    rw [tvPriorAEGrad_apply, map_smul, map_sum]
    congr 1
    have hite : ∀ α, imageBlock hm j (if pixelDiffVec α x = 0 then 0
        else ‖pixelDiffVec α x‖⁻¹ • (pixelDiffCLM α).adjoint (pixelDiffVec α x)) =
        ‖pixelDiffVec α x‖⁻¹ • imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x)) :=
      fun α ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hx α)), map_smul]
    simp_rw [hite]
    symm
    refine Finset.sum_subset (Finset.subset_univ (blockActivePixels hm j)) fun α _ hα ↦ ?_
    rw [imageBlock_adjoint_pixelDiffCLM_eq_zero_of_notMem hm hα, smul_zero]
  rw [imageBlock_gradient_smoothedTVPotential hm δ hε j x, hgrad_ae, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hδ]
  have hterm : ∀ α ∈ blockActivePixels hm j,
      ‖(Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ •
          imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x)) -
        ‖pixelDiffVec α x‖⁻¹ •
          imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x))‖ ≤
        2 * (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)) := fun α _ ↦ by
    have hnorm_pos : 0 < ‖pixelDiffVec α x‖ := norm_pos_iff.mpr (hx α)
    have hr_pos : 0 < Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
    have hle : ‖pixelDiffVec α x‖ ≤ Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) :=
      norm_le_smoothNormKernel hε.le (pixelDiffVec α x)
    have hinv_le : (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹ ≤ ‖pixelDiffVec α x‖⁻¹ :=
      inv_anti₀ hnorm_pos hle
    have hvec : ‖imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x))‖ ≤
        2 * ‖pixelDiffVec α x‖ := by
      calc ‖imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x))‖
          ≤ ‖(pixelDiffCLM α).adjoint (pixelDiffVec α x)‖ := norm_imageBlock_le hm j _
        _ ≤ ‖(pixelDiffCLM α).adjoint‖ * ‖pixelDiffVec α x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * ‖pixelDiffVec α x‖ :=
            mul_le_mul_of_nonneg_right (opNorm_adjoint_pixelDiffCLM_le_two α) (norm_nonneg _)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hinv_le), neg_sub]
    calc (‖pixelDiffVec α x‖⁻¹ - (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹) *
          ‖imageBlock hm j ((pixelDiffCLM α).adjoint (pixelDiffVec α x))‖
        ≤ (‖pixelDiffVec α x‖⁻¹ - (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))⁻¹) *
            (2 * ‖pixelDiffVec α x‖) := mul_le_mul_of_nonneg_left hvec (sub_nonneg.mpr hinv_le)
      _ = 2 * (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)) := by
          field_simp [hnorm_pos.ne', hr_pos.ne']
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum] at hsum
  calc δ * ‖∑ α ∈ blockActivePixels hm j, _‖
      ≤ δ * (2 * ∑ α ∈ blockActivePixels hm j,
          (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))) :=
        mul_le_mul_of_nonneg_left hsum hδ
    _ = 2 * δ * ∑ α ∈ blockActivePixels hm j,
          (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)) := by ring

end SmoothAndAEDrift


end Papers.arxiv_2409_09810
