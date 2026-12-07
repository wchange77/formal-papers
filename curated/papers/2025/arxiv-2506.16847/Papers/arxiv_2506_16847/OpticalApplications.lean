module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16847.OpticalMetrics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Optical Design Principles: Beam Homogenization, Speckle Reduction, and Adaptive Control

Formalization under standard Lean axioms of the optical engineering applications and variational
design principles from Section 6 of Moriya (`arXiv:2506.16847v1`):

1. **Controlled Beam Homogenization** (`\ref{eq:homogenized_beam}`–`\ref{eq:optimization_target}`,
   Section 6.1): `chaoticModalField`, `chaoticApertureField`, `chaoticApertureModalField`,
   `homogenizedField`, unit-disk aperture convolution integrability and modal linearity from
   `G ∈ L¹(ℝ²)` alone (`integrable_indicator_ball_mul_sub`,
   `homogenizedField_chaoticApertureModalField`, `homogenizedField_zernike_eq`),
   `homogenizedBeamIntensity`, `beamUniformityMetric`, `homogenizationObjective`, continuity
   (`continuous_homogenizationObjective_modal`), and compact box / ball minimizer existence
   (`exists_minimizer_homogenizationObjective_on_box`,
   `exists_minimizer_homogenizationObjective_on_closedBall`).
2. **Speckle Reduction through Fractal Mixing**
   (`\ref{eq:speckle_reduction}`–`\ref{eq:speckle_optimization}`, Section 6.2):
   `speckleVariance`, `gaussianModalStrehl` (coupled to `chaoticStrehl`),
   `speckleOptimizationObj`, compact box minimizer existence
   (`exists_minimizer_speckleOptimizationObj_on_box`,
   `exists_minimizer_speckleOptimizationObj_gaussian_on_box`), global orthant minimization in the
   subcritical regime (`exists_global_minimizer_speckleOptimizationObj_gaussian`), and directional
   first-order stationarity (`hasDerivAt_speckleOptimizationObj_gaussian`,
   `speckleOptimizationObj_gaussian_firstOrder_iff`).
3. **Adaptive Wavefront Control** (`\ref{eq:adaptive_decomposition}`–`\ref{eq:adaptive_cost}`,
   Section 6.3): `adaptiveWavefrontDecomp`, `adaptiveWavefrontError`, `adaptiveControlCost`,
   coercivity, completed-square decomposition, unique global minimizer, strict convexity,
   first-order optimality equivalence, and non-vacuity witness on valid Zernike modes.

## Source correspondence

- `ACH_16.tex` (`arXiv:2506.16847v1`): Section 6 (`\ref{sec:apps}`,
  lines 939–1010).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2506_16847

private lemma volume_real_ball_unit :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  have h1 := Polynomial.zernikeDisk_zero_zero_pupil_mean_ne_zero.1
  simp only [Polynomial.zernikeDisk_zero_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [one_div, inv_mul_eq_iff_eq_mul₀ Real.pi_pos.ne', mul_one] at h1
  exact h1

private lemma volume_ball_unit :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi := by
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← volume_real_ball_unit, Measure.real, ENNReal.ofReal_toReal hfin]

/-! ### Section 1: Controlled Beam Homogenization -/

section BeamHomogenization

/-- Modal complex optical wavefront field $\sum_{j} C_j Z_j(x)$. -/
def chaoticModalField {M : ℕ} (C : Fin M → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ((∑ j : Fin M, C j * Z j x : ℝ) : ℂ)

/-- Definitional equation for `chaoticModalField`. -/
theorem chaoticModalField_def {M : ℕ} (C : Fin M → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) :
    chaoticModalField C Z = fun x ↦ ((∑ j : Fin M, C j * Z j x : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `chaoticModalField`. -/
@[simp, grind =]
theorem chaoticModalField_apply {M : ℕ} (C : Fin M → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticModalField C Z x = ((∑ j : Fin M, C j * Z j x : ℝ) : ℂ) := by rfl

/-- Aperture-truncated optical wavefront field $\mathbf{1}_A(x) W(x)$. -/
def chaoticApertureField (A : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℂ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  A.indicator W

/-- Definitional equation for `chaoticApertureField`. -/
theorem chaoticApertureField_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℂ) :
    chaoticApertureField A W = A.indicator W := by rfl

/-- Pointwise evaluation of `chaoticApertureField`. -/
@[simp, grind =]
theorem chaoticApertureField_apply (A : Set (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticApertureField A W x = A.indicator W x := by rfl

/-- Unit-disk aperture-truncated modal wavefront field
$\mathbf{1}_{B(0, 1)}(x) \sum_j C_j Z_j(x)$. -/
def chaoticApertureModalField {M : ℕ} (C : Fin M → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (chaoticModalField C Z)

/-- Definitional equation for `chaoticApertureModalField`. -/
theorem chaoticApertureModalField_def {M : ℕ} (C : Fin M → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) :
    chaoticApertureModalField C Z =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (chaoticModalField C Z) := by rfl

/-- Pointwise evaluation of `chaoticApertureModalField`. -/
@[simp, grind =]
theorem chaoticApertureModalField_apply {M : ℕ} (C : Fin M → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticApertureModalField C Z x =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (chaoticModalField C Z) x := by
  rfl

/-- Homogenized optical field $(W \ast G)(r)$ via `MeasureTheory.convolution`. -/
def homogenizedField (W G : EuclideanSpace ℝ (Fin 2) → ℂ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  MeasureTheory.convolution W G (ContinuousLinearMap.mul ℝ ℂ) volume

/-- Definitional equation for `homogenizedField`. -/
theorem homogenizedField_def (W G : EuclideanSpace ℝ (Fin 2) → ℂ) :
    homogenizedField W G =
      MeasureTheory.convolution W G (ContinuousLinearMap.mul ℝ ℂ) volume := by rfl

/-- Pointwise integral formula for `homogenizedField`. -/
@[simp, grind =]
theorem homogenizedField_apply (W G : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    homogenizedField W G r = ∫ y : EuclideanSpace ℝ (Fin 2), W y * G (r - y) := by rfl

/-- General modal convolution linearity for `homogenizedField (chaoticModalField C Z) G`. -/
theorem homogenizedField_chaoticModalField {M : ℕ} (C : Fin M → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (G : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2))
    (hInt : ∀ j, Integrable (fun y ↦ (Z j y : ℂ) * G (r - y))) :
    homogenizedField (chaoticModalField C Z) G r =
      ∑ j : Fin M, (C j : ℂ) * homogenizedField (fun y ↦ (Z j y : ℂ)) G r := by
  have heq : (fun y ↦ chaoticModalField C Z y * G (r - y)) =
      fun y ↦ ∑ j : Fin M, (C j : ℂ) * ((Z j y : ℂ) * G (r - y)) := funext fun y ↦ by
    simp only [chaoticModalField_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [homogenizedField_apply]
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦ (hInt j).const_mul (C j : ℂ)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- For any function `f` continuous on `Metric.closedBall 0 1` and any `G ∈ L¹(ℝ²)`, the
unit-disk-truncated product `y ↦ 1_{B(0, 1)}(y) f(y) G(r - y)` is integrable on `ℝ²`. -/
theorem integrable_indicator_ball_mul_sub
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : Integrable G volume)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun z ↦ (f z : ℂ)) y *
        G (r - y)) volume := by
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn hf
  let B' : ℝ := max 0 B
  have hB'0 : 0 ≤ B' := le_max_left 0 B
  have hfC : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ (f z : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hf.mono Metric.ball_subset_closedBall)
  have hφ_meas : AEStronglyMeasurable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun z ↦ (f z : ℂ))) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hfC.aestronglyMeasurable measurableSet_ball)
  have hGr : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ G (r - y)) volume :=
    (volume.measurePreserving_sub_left r).integrable_comp_of_integrable hG
  refine (hGr.norm.const_mul B').mono' (hφ_meas.mul hGr.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  · simp only [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hfy0 : |f y| ≤ B := by
      simpa [Real.norm_eq_abs] using hB y (Metric.ball_subset_closedBall hy)
    have hfy : |f y| ≤ B' := hfy0.trans (le_max_right 0 B)
    exact mul_le_mul_of_nonneg_right hfy (norm_nonneg _)
  · simp only [Set.indicator_of_notMem hy, zero_mul, norm_zero]
    exact mul_nonneg hB'0 (norm_nonneg _)

/-- Modal convolution linearity on the unit-disk aperture from `Integrable G volume` alone. -/
theorem homogenizedField_chaoticApertureModalField {M : ℕ} (C : Fin M → ℝ)
    {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ∀ j, ContinuousOn (Z j) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : Integrable G volume)
    (r : EuclideanSpace ℝ (Fin 2)) :
    homogenizedField (chaoticApertureModalField C Z) G r =
      ∑ j : Fin M, (C j : ℂ) *
        homogenizedField
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun z ↦ (Z j z : ℂ)))
          G r := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        chaoticApertureModalField C Z y * G (r - y)) =
      fun y ↦ ∑ j : Fin M, (C j : ℂ) *
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun z ↦ (Z j z : ℂ)) y *
          G (r - y)) := funext fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · simp only [chaoticApertureModalField_apply, chaoticModalField_apply,
        Set.indicator_of_mem hy, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [chaoticApertureModalField_apply, Set.indicator_of_notMem hy]
  simp only [homogenizedField_apply]
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_indicator_ball_mul_sub (hZ j) hG r).const_mul (C j : ℂ)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Specialization of `homogenizedField_chaoticApertureModalField` to valid Cartesian Zernike
modes `Polynomial.zernikeDisk` for any `G ∈ L¹(ℝ²)`. -/
theorem homogenizedField_zernike_eq {M : ℕ} (C : Fin M → ℝ)
    (idx : Fin M → Polynomial.ValidZernikeIndex)
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : Integrable G volume)
    (r : EuclideanSpace ℝ (Fin 2)) :
    homogenizedField
        (chaoticApertureModalField C
          (fun j ↦ Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2)) G r =
      ∑ j : Fin M, (C j : ℂ) *
        homogenizedField
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
            (fun z ↦ (Polynomial.zernikeDisk (idx j).1.1 (idx j).1.2 z : ℂ))) G r :=
  homogenizedField_chaoticApertureModalField C
    (fun j ↦ (Polynomial.continuous_zernikeDisk (idx j).1.1 (idx j).1.2).continuousOn) hG r

/-- Output intensity $I_{\mathrm{out}}(r) = I_0 \lvert (W \ast G)(r) \rvert^2$. -/
def homogenizedBeamIntensity (I₀ : ℝ) (W G : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ := I₀ * ‖homogenizedField W G r‖ ^ 2

/-- Definitional equation for `homogenizedBeamIntensity`. -/
theorem homogenizedBeamIntensity_def (I₀ : ℝ) (W G : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    homogenizedBeamIntensity I₀ W G r = I₀ * ‖homogenizedField W G r‖ ^ 2 := by rfl

/-- Nonnegativity of `homogenizedBeamIntensity` when `0 ≤ I₀`. -/
theorem homogenizedBeamIntensity_nonneg {I₀ : ℝ} (hI₀ : 0 ≤ I₀)
    (W G : EuclideanSpace ℝ (Fin 2) → ℂ) (r : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ homogenizedBeamIntensity I₀ W G r := by rw [homogenizedBeamIntensity_def]; positivity

/-- Beam uniformity metric $\mathcal{U}(A, I_{\mathrm{out}}) = 1 - \sigma_I / \langle I \rangle$. -/
def beamUniformityMetric (A : Set (EuclideanSpace ℝ (Fin 2)))
    (I_out : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  let mean_I := (volume.real A)⁻¹ * ∫ r in A, I_out r
  let σ_I := Real.sqrt ((volume.real A)⁻¹ * ∫ r in A, (I_out r - mean_I) ^ 2)
  1 - σ_I / mean_I

/-- Definitional equation for `beamUniformityMetric`. -/
theorem beamUniformityMetric_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (I_out : EuclideanSpace ℝ (Fin 2) → ℝ) :
    beamUniformityMetric A I_out =
      let mean_I := (volume.real A)⁻¹ * ∫ r in A, I_out r
      let σ_I := Real.sqrt ((volume.real A)⁻¹ * ∫ r in A, (I_out r - mean_I) ^ 2)
      1 - σ_I / mean_I := by rfl

/-- Upper bound `beamUniformityMetric A I_out ≤ 1` for positive mean intensity. -/
theorem beamUniformityMetric_le_one {A : Set (EuclideanSpace ℝ (Fin 2))}
    {I_out : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hmean : 0 < (volume.real A)⁻¹ * ∫ r in A, I_out r) :
    beamUniformityMetric A I_out ≤ 1 := by
  rw [beamUniformityMetric_def]
  exact sub_le_self 1 (div_nonneg (Real.sqrt_nonneg _) hmean.le)

/-- Nonzero constant intensity on a positive finite-volume aperture achieves unit uniformity `1`. -/
theorem beamUniformityMetric_const {A : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ}
    (hA_pos : 0 < volume.real A) (hc : c ≠ 0) :
    beamUniformityMetric A (fun _ ↦ c) = 1 := by
  rw [beamUniformityMetric_def]
  have hmean : (volume.real A)⁻¹ * ∫ _r in A, c = c := by
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
  have hvar : Real.sqrt ((volume.real A)⁻¹ * ∫ _r in A, (c - c) ^ 2) = 0 := by simp
  dsimp only; rw [hmean, hvar, (div_eq_iff hc).mpr (zero_mul c).symm, sub_zero]

/-- Homogenization objective $\chi^2 = \int_A [I_{\mathrm{out}}(r) - I_{\mathrm{target}}(r)]^2$. -/
def homogenizationObjective (A : Set (EuclideanSpace ℝ (Fin 2)))
    (I_out I_target : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ r in A, (I_out r - I_target r) ^ 2

/-- Definitional equation for `homogenizationObjective`. -/
theorem homogenizationObjective_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (I_out I_target : EuclideanSpace ℝ (Fin 2) → ℝ) :
    homogenizationObjective A I_out I_target = ∫ r in A, (I_out r - I_target r) ^ 2 := by rfl

/-- Nonnegativity of `homogenizationObjective`. -/
theorem homogenizationObjective_nonneg (A : Set (EuclideanSpace ℝ (Fin 2)))
    (I_out I_target : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ homogenizationObjective A I_out I_target := by
  rw [homogenizationObjective_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Zero-objective characterization: `homogenizationObjective A I_out I_target = 0` iff
`I_out = I_target` almost everywhere on `A` (assuming integrability). -/
theorem homogenizationObjective_eq_zero_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    {I_out I_target : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h_int : IntegrableOn (fun r ↦ (I_out r - I_target r) ^ 2) A) :
    homogenizationObjective A I_out I_target = 0 ↔ I_out =ᵐ[volume.restrict A] I_target := by
  rw [homogenizationObjective_def,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) h_int]
  constructor <;> intro h <;> filter_upwards [h] with r hr
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
  · simp [hr]

/-- **Continuity of the Beam Homogenization Objective** (`\ref{eq:optimization_target}`): for any
finite-measure target region `A`, `G ∈ L¹(ℝ²)`, modes `Z j` continuous on `Metric.closedBall 0 1`,
and `I_target ∈ L²(A)`, the objective `C ↦ χ²(C)` is continuous on `Fin M → ℝ`. -/
theorem continuous_homogenizationObjective_modal
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : volume A < ⊤) (I₀ : ℝ)
    {M : ℕ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ∀ j, ContinuousOn (Z j) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : Integrable G volume)
    {I_target : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hIt : MemLp I_target 2 (volume.restrict A)) :
    Continuous (fun C : Fin M → ℝ ↦
      homogenizationObjective A
        (homogenizedBeamIntensity I₀ (chaoticApertureModalField C Z) G) I_target) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let φ : Fin M → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun j ↦ D.indicator (fun z ↦ (Z j z : ℂ))
  let ψ : Fin M → EuclideanSpace ℝ (Fin 2) → ℂ := fun j ↦ homogenizedField (φ j) G
  have hB : ∀ j : Fin M, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Metric.closedBall 0 1, |Z j x| ≤ B := fun j ↦ by
    obtain ⟨B, hBj⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn (hZ j)
    have h1 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |Z j x| ≤ B := fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hBj x hx
    exact ⟨max 0 B, le_max_left 0 B, fun x hx ↦ (h1 x hx).trans (le_max_right 0 B)⟩
  choose B hB0 hB_le using hB
  have hφ_meas : ∀ j : Fin M, AEStronglyMeasurable (φ j) volume := fun j ↦ by
    have hfC : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Z j z : ℂ)) D :=
      Complex.continuous_ofReal.comp_continuousOn ((hZ j).mono Metric.ball_subset_closedBall)
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hfC.aestronglyMeasurable measurableSet_ball)
  have hψ_meas : ∀ j : Fin M, AEStronglyMeasurable (ψ j) (volume.restrict A) := fun j ↦
    ((hφ_meas j).convolution hG.aestronglyMeasurable
      (L := ContinuousLinearMap.mul ℝ ℂ)).restrict
  let Gn : ℝ := ∫ y : EuclideanSpace ℝ (Fin 2), ‖G y‖
  have hGn0 : 0 ≤ Gn := integral_nonneg fun _ ↦ norm_nonneg _
  have hψ_bdd : ∀ j : Fin M, ∀ r : EuclideanSpace ℝ (Fin 2), ‖ψ j r‖ ≤ B j * Gn := fun j r ↦ by
    dsimp [ψ, homogenizedField]
    rw [MeasureTheory.convolution_def]
    have hGr : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ G (r - y)) volume :=
      (volume.measurePreserving_sub_left r).integrable_comp_of_integrable hG
    have hsub_eq : ∫ y : EuclideanSpace ℝ (Fin 2), ‖G (r - y)‖ = Gn :=
      integral_sub_left_eq_self (fun y ↦ ‖G y‖) volume r
    calc ‖∫ y, (ContinuousLinearMap.mul ℝ ℂ) (φ j y) (G (r - y))‖
        ≤ ∫ y, ‖φ j y * G (r - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B j * ‖G (r - y)‖ := by
          refine integral_mono (integrable_indicator_ball_mul_sub (hZ j) hG r).norm
            (hGr.norm.const_mul (B j)) fun y ↦ ?_
          by_cases hy : y ∈ D
          · simp only [φ, Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hB_le j y (Metric.ball_subset_closedBall hy))
              (norm_nonneg _)
          · simp only [φ, Set.indicator_of_notMem hy, zero_mul, norm_zero]
            exact mul_nonneg (hB0 j) (norm_nonneg _)
      _ = B j * Gn := by rw [integral_const_mul, hsub_eq]
  have hI_eq : ∀ (C : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 2)),
      homogenizedBeamIntensity I₀ (chaoticApertureModalField C Z) G r =
        I₀ * ‖∑ j : Fin M, (C j : ℂ) * ψ j r‖ ^ 2 := fun C r ↦ by
    rw [homogenizedBeamIntensity_def, homogenizedField_chaoticApertureModalField C hZ hG r]
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA⟩
  have hIt2 : Integrable (fun r ↦ I_target r ^ 2) (volume.restrict A) :=
    (hIt.integrable_mul hIt).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
  rw [continuous_iff_continuousAt]
  intro C₀
  let K : ℝ := ∑ j : Fin M, (|C₀ j| + 1) * (B j * Gn)
  have hK0 : 0 ≤ K :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (mul_nonneg (hB0 j) hGn0)
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun r ↦ 2 * (|I₀| * K ^ 2) ^ 2 + 2 * I_target r ^ 2
  have h_nhds : {C : Fin M → ℝ | ∀ j : Fin M, |C j - C₀ j| ≤ 1} ∈ 𝓝 C₀ := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds C₀ zero_lt_one) fun C hC j ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hC
    exact (norm_le_pi_norm (C - C₀) j).trans hC
  simp_rw [homogenizationObjective_def, hI_eq]
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun C ↦ ?_) ?_ ((integrable_const _).add (hIt2.const_mul 2))
    (Eventually.of_forall fun r ↦ ?_)
  · have hsum_meas : AEStronglyMeasurable
        (fun r ↦ ∑ j : Fin M, (C j : ℂ) * ψ j r) (volume.restrict A) :=
      Finset.aemeasurable_fun_sum Finset.univ
        (fun j _ ↦ (hψ_meas j).aemeasurable.const_mul (C j : ℂ)) |>.aestronglyMeasurable
    exact (((hsum_meas.norm.pow 2).const_mul I₀).sub hIt.aestronglyMeasurable).pow 2
  · filter_upwards [h_nhds] with C hC
    refine Eventually.of_forall fun r ↦ ?_
    have hnorm_sum : ‖∑ j : Fin M, (C j : ℂ) * ψ j r‖ ≤ K := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hCj : |C j| ≤ |C₀ j| + 1 := by
        linarith [(abs_sub_abs_le_abs_sub (C j) (C₀ j)).trans (hC j)]
      exact mul_le_mul hCj (hψ_bdd j r) (norm_nonneg _) (by positivity)
    have hI_le : |I₀ * ‖∑ j : Fin M, (C j : ℂ) * ψ j r‖ ^ 2| ≤ |I₀| * K ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖∑ j : Fin M, (C j : ℂ) * ψ j r‖)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2) (abs_nonneg _)
    set u : ℝ := I₀ * ‖∑ j : Fin M, (C j : ℂ) * ψ j r‖ ^ 2
    set v : ℝ := I_target r
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have huv : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
    have hu2 : u ^ 2 ≤ (|I₀| * K ^ 2) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hI_le 2
    dsimp only [bound]
    linarith
  · exact ((Continuous.mul continuous_const
      ((continuous_finsetSum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const).norm.pow
        2)).sub continuous_const).pow 2 |>.continuousAt

/-- **Existence of Optimal Modal Homogenization Parameters on a Box**
(`\ref{eq:optimization_target}`): on any nonempty compact parameter box
`∏_j [a_j, b_j]`, `homogenizationObjective` attains its global minimum. -/
theorem exists_minimizer_homogenizationObjective_on_box
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : volume A < ⊤) (I₀ : ℝ)
    {M : ℕ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ∀ j, ContinuousOn (Z j) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : Integrable G volume)
    {I_target : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hIt : MemLp I_target 2 (volume.restrict A))
    {a b : Fin M → ℝ} (hab : ∀ j, a j ≤ b j) :
    ∃ C₀ ∈ Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)),
      ∀ C ∈ Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)),
        homogenizationObjective A
          (homogenizedBeamIntensity I₀ (chaoticApertureModalField C₀ Z) G) I_target ≤
        homogenizationObjective A
          (homogenizedBeamIntensity I₀ (chaoticApertureModalField C Z) G) I_target :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨a, fun j _ ↦ Set.left_mem_Icc.mpr (hab j)⟩
    (continuous_homogenizationObjective_modal hA I₀ hZ hG hIt).continuousOn

/-- **Existence of Optimal Modal Homogenization Parameters on a Closed Ball**
(`\ref{eq:optimization_target}`): on any closed ball `Metric.closedBall 0 R` (`R ≥ 0`),
`homogenizationObjective` attains its global minimum. -/
theorem exists_minimizer_homogenizationObjective_on_closedBall
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : volume A < ⊤) (I₀ : ℝ)
    {M : ℕ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ∀ j, ContinuousOn (Z j) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : Integrable G volume)
    {I_target : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hIt : MemLp I_target 2 (volume.restrict A))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C₀ ∈ Metric.closedBall (0 : Fin M → ℝ) R,
      ∀ C ∈ Metric.closedBall (0 : Fin M → ℝ) R,
        homogenizationObjective A
          (homogenizedBeamIntensity I₀ (chaoticApertureModalField C₀ Z) G) I_target ≤
        homogenizationObjective A
          (homogenizedBeamIntensity I₀ (chaoticApertureModalField C Z) G) I_target :=
  (isCompact_closedBall (0 : Fin M → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩
    (continuous_homogenizationObjective_modal hA I₀ hZ hG hIt).continuousOn

end BeamHomogenization

/-! ### Section 2: Speckle Reduction through Fractal Mixing -/

section SpeckleReduction

/-- Speckle variance $\sigma_{\mathrm{speckle}}^2 = \sigma_0^2 \exp\bigl(-\sum_j \frac{\omega_j^2}
{\omega_j + \omega_{\mathrm{coh}}}\bigr)$. -/
def speckleVariance {M : ℕ} (σ₀_sq ω_coh : ℝ) (ω : Fin M → ℝ) : ℝ :=
  σ₀_sq * Real.exp (-(∑ j : Fin M, (ω j) ^ 2 / (ω j + ω_coh)))

/-- Definitional equation for `speckleVariance`. -/
theorem speckleVariance_def {M : ℕ} (σ₀_sq ω_coh : ℝ) (ω : Fin M → ℝ) :
    speckleVariance σ₀_sq ω_coh ω =
      σ₀_sq * Real.exp (-(∑ j : Fin M, (ω j) ^ 2 / (ω j + ω_coh))) := by rfl

/-- Nonnegativity and upper bound `0 ≤ speckleVariance ≤ σ₀_sq` for
`σ₀_sq ≥ 0, ω_coh > 0, ω ≥ 0`. -/
theorem speckleVariance_bounds {M : ℕ} {σ₀_sq ω_coh : ℝ} (hσ : 0 ≤ σ₀_sq) (hcoh : 0 < ω_coh)
    {ω : Fin M → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    0 ≤ speckleVariance σ₀_sq ω_coh ω ∧ speckleVariance σ₀_sq ω_coh ω ≤ σ₀_sq := by
  rw [speckleVariance_def]
  have hsum : 0 ≤ ∑ j : Fin M, (ω j) ^ 2 / (ω j + ω_coh) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (by linarith [hω j])
  have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum)
  exact ⟨by positivity, by nlinarith⟩

/-- Monotone decrease of `speckleVariance` in nonnegative weights `ω` when `ω_coh > 0`. -/
theorem speckleVariance_antitoneOn {M : ℕ} {σ₀_sq ω_coh : ℝ} (hσ : 0 ≤ σ₀_sq) (hcoh : 0 < ω_coh)
    {ω₁ ω₂ : Fin M → ℝ} (h1 : ∀ j, 0 ≤ ω₁ j) (hle : ∀ j, ω₁ j ≤ ω₂ j) :
    speckleVariance σ₀_sq ω_coh ω₂ ≤ speckleVariance σ₀_sq ω_coh ω₁ := by
  rw [speckleVariance_def, speckleVariance_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hσ
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hden1 : 0 < ω₁ j + ω_coh := by linarith [h1 j]
  have hden2 : 0 < ω₂ j + ω_coh := by linarith [h1 j, hle j]
  rw [div_le_div_iff₀ hden1 hden2]
  have hfact : ω₂ j ^ 2 * (ω₁ j + ω_coh) - ω₁ j ^ 2 * (ω₂ j + ω_coh) =
      (ω₂ j - ω₁ j) * (ω₁ j * ω₂ j + ω_coh * (ω₁ j + ω₂ j)) := by ring
  have hpos : 0 ≤ (ω₂ j - ω₁ j) * (ω₁ j * ω₂ j + ω_coh * (ω₁ j + ω₂ j)) :=
    mul_nonneg (sub_nonneg.mpr (hle j)) (add_nonneg (mul_nonneg (h1 j) (by linarith [h1 j, hle j]))
      (mul_nonneg hcoh.le (by linarith [h1 j, hle j])))
  linarith

/-- Canonical Gaussian-phase modal Strehl model defined via `chaoticStrehl` of a centered
Gaussian phase with total variance `max 0 (∑ j, ω j)`. -/
def gaussianModalStrehl {M : ℕ} (ω : Fin M → ℝ) : ℝ :=
  chaoticStrehl (gaussianReal 0 (Real.toNNReal (∑ j : Fin M, ω j))) id

/-- Definitional equation for `gaussianModalStrehl`. -/
theorem gaussianModalStrehl_def {M : ℕ} (ω : Fin M → ℝ) :
    gaussianModalStrehl ω =
      chaoticStrehl (gaussianReal 0 (Real.toNNReal (∑ j : Fin M, ω j))) id := by rfl

/-- Exact exponential form `gaussianModalStrehl ω = exp(- max 0 (∑ j, ω j))` via
`chaoticStrehl_gaussianReal`. -/
theorem gaussianModalStrehl_eq_exp_neg_max {M : ℕ} (ω : Fin M → ℝ) :
    gaussianModalStrehl ω = Real.exp (-(max 0 (∑ j : Fin M, ω j))) := by
  rw [gaussianModalStrehl_def, chaoticStrehl_gaussianReal]
  by_cases h0 : 0 ≤ ∑ j : Fin M, ω j
  · rw [Real.coe_toNNReal _ h0, max_eq_right h0]
  · have hle : ∑ j : Fin M, ω j ≤ 0 := le_of_not_ge h0
    rw [Real.toNNReal_of_nonpos hle, NNReal.coe_zero, max_eq_left hle]

/-- On nonnegative modal variances `ω_j ≥ 0`, `gaussianModalStrehl ω = exp(- ∑ j, ω j)`. -/
theorem gaussianModalStrehl_eq_exp_neg_sum {M : ℕ} {ω : Fin M → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    gaussianModalStrehl ω = Real.exp (-(∑ j : Fin M, ω j)) := by
  rw [gaussianModalStrehl_eq_exp_neg_max, max_eq_right (Finset.sum_nonneg fun j _ ↦ hω j)]

/-- Unit-interval containment `gaussianModalStrehl ω ∈ [0, 1]`. -/
theorem gaussianModalStrehl_mem_Icc {M : ℕ} (ω : Fin M → ℝ) :
    gaussianModalStrehl ω ∈ Set.Icc 0 1 :=
  ⟨chaoticStrehl_nonneg _ _, chaoticStrehl_le_one _ _⟩

/-- Continuity of `gaussianModalStrehl` on `Fin M → ℝ`. -/
theorem continuous_gaussianModalStrehl {M : ℕ} : Continuous (@gaussianModalStrehl M) := by
  rw [funext gaussianModalStrehl_eq_exp_neg_max]
  fun_prop

/-- Coupled speckle-Strehl trade-off objective
$\alpha \sigma_{\mathrm{speckle}}^2(\omega) + (1 - \alpha)(1 - S_{\mathrm{chaos}}(\omega))$
(`\ref{eq:speckle_optimization}`). -/
def speckleOptimizationObj {M : ℕ} (α σ₀_sq ω_coh : ℝ) (S_fn : (Fin M → ℝ) → ℝ)
    (ω : Fin M → ℝ) : ℝ :=
  α * speckleVariance σ₀_sq ω_coh ω + (1 - α) * (1 - S_fn ω)

/-- Definitional equation for `speckleOptimizationObj`. -/
theorem speckleOptimizationObj_def {M : ℕ} (α σ₀_sq ω_coh : ℝ) (S_fn : (Fin M → ℝ) → ℝ)
    (ω : Fin M → ℝ) :
    speckleOptimizationObj α σ₀_sq ω_coh S_fn ω =
      α * speckleVariance σ₀_sq ω_coh ω + (1 - α) * (1 - S_fn ω) := by rfl

/-- Unit-interval containment `speckleOptimizationObj ∈ [0, 1]` when `α, σ₀_sq, S_fn ω ∈ [0, 1]`. -/
theorem speckleOptimizationObj_mem_Icc {M : ℕ} {α σ₀_sq ω_coh : ℝ}
    {S_fn : (Fin M → ℝ) → ℝ} (hα : α ∈ Set.Icc 0 1) (hσ : σ₀_sq ∈ Set.Icc 0 1)
    (hcoh : 0 < ω_coh) {ω : Fin M → ℝ} (hω : ∀ j, 0 ≤ ω j) (hS : S_fn ω ∈ Set.Icc 0 1) :
    speckleOptimizationObj α σ₀_sq ω_coh S_fn ω ∈ Set.Icc 0 1 := by
  rw [speckleOptimizationObj_def]
  have hb := speckleVariance_bounds hσ.1 hcoh hω
  have hv1 : speckleVariance σ₀_sq ω_coh ω ≤ 1 := hb.2.trans hσ.2
  refine ⟨?_, ?_⟩ <;> nlinarith [hb.1, hα.1, hα.2, hS.1, hS.2]

/-- **Existence of Optimal Speckle-Trade-Off Weights on a Compact Box**
(`\ref{eq:speckle_optimization}`): for any continuous Strehl functional `S_fn`, `ω_coh > 0`, and
`W_max ≥ 0`, `speckleOptimizationObj` attains its minimum on `[0, W_max]^M`. -/
theorem exists_minimizer_speckleOptimizationObj_on_box {M : ℕ} (α σ₀_sq : ℝ)
    {ω_coh W_max : ℝ} (hcoh : 0 < ω_coh) (hW : 0 ≤ W_max)
    {S_fn : (Fin M → ℝ) → ℝ} (hS_cont : Continuous S_fn) :
    ∃ ω₀ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc 0 W_max),
      ∀ ω ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc 0 W_max),
        speckleOptimizationObj α σ₀_sq ω_coh S_fn ω₀ ≤
          speckleOptimizationObj α σ₀_sq ω_coh S_fn ω := by
  let B : Set (Fin M → ℝ) := Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc 0 W_max)
  have hcont_var : ContinuousOn (speckleVariance σ₀_sq ω_coh) B := by
    refine ContinuousOn.mul continuousOn_const (Real.continuous_exp.comp_continuousOn ?_)
    refine ContinuousOn.neg (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
    refine ContinuousOn.div ((continuous_apply j).pow 2).continuousOn
      ((continuous_apply j).add continuous_const).continuousOn fun ω hω ↦ ?_
    have hj : 0 ≤ ω j := (hω j (Set.mem_univ j)).1
    linarith
  have hcont : ContinuousOn (speckleOptimizationObj α σ₀_sq ω_coh S_fn) B :=
    (hcont_var.const_mul α).add ((continuous_const.sub hS_cont).continuousOn.const_mul (1 - α))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨0, fun _ _ ↦ Set.left_mem_Icc.mpr hW⟩ hcont

/-- Specialization of `exists_minimizer_speckleOptimizationObj_on_box` to the canonical Gaussian
Strehl model `gaussianModalStrehl`. -/
theorem exists_minimizer_speckleOptimizationObj_gaussian_on_box {M : ℕ} (α σ₀_sq : ℝ)
    {ω_coh W_max : ℝ} (hcoh : 0 < ω_coh) (hW : 0 ≤ W_max) :
    ∃ ω₀ ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc 0 W_max),
      ∀ ω ∈ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc 0 W_max),
        speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl ω₀ ≤
          speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl ω :=
  exists_minimizer_speckleOptimizationObj_on_box α σ₀_sq hcoh hW continuous_gaussianModalStrehl

/-- **Global Orthant Minimization for Gaussian Strehl** (`\ref{eq:speckle_optimization}`): in the
subcritical regime `α * σ₀_sq ≤ 1 - α` (`α ≤ 1`, `0 < ω_coh`), `ω = 0` is a global minimizer of
`speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl` on `{ω | ∀ j, 0 ≤ ω j}`. -/
theorem exists_global_minimizer_speckleOptimizationObj_gaussian {M : ℕ}
    {α σ₀_sq ω_coh : ℝ} (hα1 : α ≤ 1) (hcoh : 0 < ω_coh)
    (hregime : α * σ₀_sq ≤ 1 - α) :
    ∃ ω₀ : Fin M → ℝ, (∀ j, 0 ≤ ω₀ j) ∧
      ∀ ω : Fin M → ℝ, (∀ j, 0 ≤ ω j) →
        speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl ω₀ ≤
          speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl ω := by
  refine ⟨0, fun _ ↦ le_rfl, fun ω hω ↦ ?_⟩
  rw [speckleOptimizationObj_def, speckleOptimizationObj_def,
    speckleVariance_def, speckleVariance_def,
    gaussianModalStrehl_eq_exp_neg_sum (M := M) (ω := 0) (fun _ ↦ le_rfl),
    gaussianModalStrehl_eq_exp_neg_sum hω]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_one, sub_self, mul_zero, add_zero]
  let S : ℝ := ∑ j : Fin M, ω j
  let U : ℝ := ∑ j : Fin M, (ω j) ^ 2 / (ω j + ω_coh)
  have hUS : U ≤ S := Finset.sum_le_sum fun j _ ↦ by
    have hden : 0 < ω j + ω_coh := by linarith [hω j]
    rw [div_le_iff₀ hden]
    nlinarith [hω j, hcoh]
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (by linarith [hω j])
  have hexp_le : Real.exp (-S) ≤ Real.exp (-U) := Real.exp_le_exp.mpr (neg_le_neg hUS)
  have hexpU_le1 : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hU0)
  have h1 : α * σ₀_sq * (1 - Real.exp (-U)) ≤ (1 - α) * (1 - Real.exp (-U)) :=
    mul_le_mul_of_nonneg_right hregime (by linarith)
  have h2 : (1 - α) * (1 - Real.exp (-U)) ≤ (1 - α) * (1 - Real.exp (-S)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **Directional Derivative of the Gaussian Speckle-Strehl Objective**: at any interior point
`ω` (`∀ j, 0 ≤ ω j`, `0 < ∑ j, ω j`), `speckleOptimizationObj` with `gaussianModalStrehl` has
exact directional derivative along `δω`. -/
theorem hasDerivAt_speckleOptimizationObj_gaussian {M : ℕ}
    (α σ₀_sq : ℝ) {ω_coh : ℝ} (hcoh : 0 < ω_coh)
    {ω : Fin M → ℝ} (hω : ∀ j, 0 ≤ ω j) (hω_pos : 0 < ∑ j : Fin M, ω j)
    (δω : Fin M → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl
        (fun j ↦ ω j + t * δω j))
      (∑ j : Fin M, δω j *
        ((1 - α) * Real.exp (-(∑ i : Fin M, ω i)) -
          α * σ₀_sq * Real.exp (-(∑ i : Fin M, (ω i) ^ 2 / (ω i + ω_coh))) *
            (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2))) 0 := by
  let s : ℝ → ℝ := fun t ↦ ∑ j : Fin M, (ω j + t * δω j)
  let u : ℝ → ℝ := fun t ↦ ∑ j : Fin M, (ω j + t * δω j) ^ 2 / (ω j + t * δω j + ω_coh)
  let g : ℝ → ℝ := fun t ↦ α * (σ₀_sq * Real.exp (-(u t))) + (1 - α) * (1 - Real.exp (-(s t)))
  have hs_cont : Continuous s := by fun_prop
  have hs0 : s 0 = ∑ i : Fin M, ω i := by simp [s]
  have hs_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < s t :=
    hs_cont.continuousAt.eventually (by rw [hs0]; exact Ioi_mem_nhds hω_pos)
  have heq : (fun t : ℝ ↦ speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl
      (fun j ↦ ω j + t * δω j)) =ᶠ[𝓝 0] g := by
    filter_upwards [hs_pos] with t ht
    simp only [speckleOptimizationObj_def, speckleVariance_def, g, u, s,
      gaussianModalStrehl_eq_exp_neg_max, max_eq_right ht.le]
  have hu_term : ∀ j : Fin M, HasDerivAt
      (fun t : ℝ ↦ (ω j + t * δω j) ^ 2 / (ω j + t * δω j + ω_coh))
      (δω j * (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2)) 0 := fun j ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ ω j + t * δω j) (δω j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δω j)).const_add (ω j)
    have hnum : HasDerivAt (fun t : ℝ ↦ (ω j + t * δω j) ^ 2)
        (2 * (ω j + 0 * δω j) * δω j) 0 := by
      simpa using hlin.fun_pow 2
    have hden : HasDerivAt (fun t : ℝ ↦ ω j + t * δω j + ω_coh) (δω j) 0 := by
      simpa using hlin.add_const ω_coh
    have hden0 : ω j + 0 * δω j + ω_coh ≠ 0 := by linarith [hω j]
    have hdiv := hnum.div hden hden0
    refine hdiv.congr_deriv ?_
    have hden0' : ω j + ω_coh ≠ 0 := by linarith [hω j]
    simp only [zero_mul, add_zero]
    field_simp [hden0']
    ring
  have hu_deriv : HasDerivAt u
      (∑ j : Fin M, δω j * (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2)) 0 := by
    convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hu_term j using 1
    ext t; simp [u]
  have hs_deriv : HasDerivAt s (∑ j : Fin M, δω j) 0 := by
    have hlin : ∀ j : Fin M, HasDerivAt (fun t : ℝ ↦ ω j + t * δω j) (δω j) 0 := fun j ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δω j)).const_add (ω j)
    convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hlin j using 1
    ext t; simp [s]
  have hterm1 : HasDerivAt (fun t : ℝ ↦ α * (σ₀_sq * Real.exp (-(u t))))
      (α * (σ₀_sq * (-(∑ j : Fin M, δω j *
        (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2)) * Real.exp (-(u 0))))) 0 :=
    (((hu_deriv.fun_neg.exp).const_mul σ₀_sq).const_mul α).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun t : ℝ ↦ (1 - α) * (1 - Real.exp (-(s t))))
      ((1 - α) * (-(-(∑ j : Fin M, δω j) * Real.exp (-(s 0))))) 0 :=
    ((((hs_deriv.fun_neg.exp).const_sub 1).const_mul (1 - α))).congr_deriv (by ring)
  refine ((hterm1.add hterm2).congr_of_eventuallyEq heq).congr_deriv ?_
  have hu0 : u 0 = ∑ i : Fin M, (ω i) ^ 2 / (ω i + ω_coh) := by simp [u]
  rw [hs0, hu0]
  have hL1 : α * (σ₀_sq * (-(∑ j : Fin M, δω j *
        (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2)) *
        Real.exp (-(∑ i : Fin M, (ω i) ^ 2 / (ω i + ω_coh))))) =
      ∑ j : Fin M, -(α * σ₀_sq *
        Real.exp (-(∑ i : Fin M, (ω i) ^ 2 / (ω i + ω_coh))) *
        (δω j * (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2))) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hL2 : (1 - α) * (-(-(∑ j : Fin M, δω j) * Real.exp (-(∑ i : Fin M, ω i)))) =
      ∑ j : Fin M, (1 - α) * Real.exp (-(∑ i : Fin M, ω i)) * δω j := by
    rw [neg_mul, neg_neg, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **First-Order Optimality Condition for Gaussian Speckle-Strehl Trade-Off**
(`\ref{eq:speckle_optimization}`): at an interior point `ω` (`∀ j, 0 ≤ ω j`, `0 < ∑ j, ω j`),
all directional derivatives vanish iff the speckle-reduction and Strehl marginal gradients balance
componentwise. -/
theorem speckleOptimizationObj_gaussian_firstOrder_iff {M : ℕ}
    (α σ₀_sq : ℝ) {ω_coh : ℝ} (hcoh : 0 < ω_coh)
    {ω : Fin M → ℝ} (hω : ∀ j, 0 ≤ ω j) (hω_pos : 0 < ∑ j : Fin M, ω j) :
    (∀ δω : Fin M → ℝ, HasDerivAt
      (fun t : ℝ ↦ speckleOptimizationObj α σ₀_sq ω_coh gaussianModalStrehl
        (fun j ↦ ω j + t * δω j)) 0 0) ↔
    ∀ j : Fin M,
      α * σ₀_sq * Real.exp (-(∑ i : Fin M, (ω i) ^ 2 / (ω i + ω_coh))) *
        (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2) =
      (1 - α) * Real.exp (-(∑ i : Fin M, ω i)) := by
  let grad : Fin M → ℝ := fun j ↦
    (1 - α) * Real.exp (-(∑ i : Fin M, ω i)) -
      α * σ₀_sq * Real.exp (-(∑ i : Fin M, (ω i) ^ 2 / (ω i + ω_coh))) *
        (ω j * (ω j + 2 * ω_coh) / (ω j + ω_coh) ^ 2)
  constructor
  · intro h0 j
    have hdir := (hasDerivAt_speckleOptimizationObj_gaussian α σ₀_sq hcoh hω hω_pos grad).unique
      (h0 grad)
    have hsq : ∑ i : Fin M, grad i ^ 2 = 0 := by simpa only [grad, sq] using hdir
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j)))).symm
  · intro hbal δω
    have hzero : ∑ j : Fin M, δω j * grad j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [grad, hbal j]
    simpa only [grad, hzero] using
      hasDerivAt_speckleOptimizationObj_gaussian α σ₀_sq hcoh hω hω_pos δω

end SpeckleReduction

/-! ### Section 3: Adaptive Wavefront Control -/

section AdaptiveControl

/-- Hybrid adaptive wavefront decomposition $\sum_j a_j Z_j(r) + \sum_k b_k \Psi_k(r)$. -/
def adaptiveWavefrontDecomp {M K : ℕ}
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : Fin M → ℝ) (b : Fin K → ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin M, a j * Z j r + ∑ k : Fin K, b k * Ψ k r

/-- Definitional equation for `adaptiveWavefrontDecomp`. -/
theorem adaptiveWavefrontDecomp_def {M K : ℕ}
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : Fin M → ℝ) (b : Fin K → ℝ) :
    adaptiveWavefrontDecomp Z Ψ a b =
      fun r ↦ ∑ j : Fin M, a j * Z j r + ∑ k : Fin K, b k * Ψ k r := by rfl

/-- Pointwise evaluation of `adaptiveWavefrontDecomp`. -/
@[simp, grind =]
theorem adaptiveWavefrontDecomp_apply {M K : ℕ}
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : Fin M → ℝ) (b : Fin K → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    adaptiveWavefrontDecomp Z Ψ a b r =
      ∑ j : Fin M, a j * Z j r + ∑ k : Fin K, b k * Ψ k r := by rfl

/-- Residual adaptive wavefront error $\Phi_{\mathrm{target}}(r) - (\sum_j a_j Z_j(r) +
\sum_k b_k \Psi_k(r))$. -/
def adaptiveWavefrontError {M K : ℕ} (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : Fin M → ℝ) (b : Fin K → ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Φ_target r - adaptiveWavefrontDecomp Z Ψ a b r

/-- Definitional equation for `adaptiveWavefrontError`. -/
theorem adaptiveWavefrontError_def {M K : ℕ} (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : Fin M → ℝ) (b : Fin K → ℝ) :
    adaptiveWavefrontError Φ_target Z Ψ a b =
      fun r ↦ Φ_target r - adaptiveWavefrontDecomp Z Ψ a b r := by rfl

/-- Pointwise evaluation of `adaptiveWavefrontError`. -/
@[simp, grind =]
theorem adaptiveWavefrontError_apply {M K : ℕ} (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : Fin M → ℝ) (b : Fin K → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    adaptiveWavefrontError Φ_target Z Ψ a b r =
      Φ_target r - adaptiveWavefrontDecomp Z Ψ a b r := by rfl

/-- Regularized adaptive control cost
$J(a, b) = \pi^{-1} \int_{B(0, 1)} \Phi_{\mathrm{error}}(r)^2 + \lambda_{\mathrm{reg}}
\sum_k b_k^2$. -/
def adaptiveControlCost {M K : ℕ} (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam_reg : ℝ) (a : Fin M → ℝ) (b : Fin K → ℝ) : ℝ :=
  ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (adaptiveWavefrontError Φ_target Z Ψ a b r) ^ 2) +
    lam_reg * ∑ k : Fin K, (b k) ^ 2

/-- Definitional equation for `adaptiveControlCost`. -/
theorem adaptiveControlCost_def {M K : ℕ} (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam_reg : ℝ) (a : Fin M → ℝ) (b : Fin K → ℝ) :
    adaptiveControlCost Φ_target Z Ψ lam_reg a b =
      ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (adaptiveWavefrontError Φ_target Z Ψ a b r) ^ 2) +
        lam_reg * ∑ k : Fin K, (b k) ^ 2 := by rfl

/-- Nonnegativity and coercivity `lam_reg * ∑ k, (b k)^2 ≤ adaptiveControlCost` when
`0 ≤ lam_reg`. -/
theorem adaptiveControlCost_nonneg_and_coercive {M K : ℕ}
    (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ) (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ) {lam_reg : ℝ} (hlam : 0 ≤ lam_reg)
    (a : Fin M → ℝ) (b : Fin K → ℝ) :
    0 ≤ adaptiveControlCost Φ_target Z Ψ lam_reg a b ∧
      lam_reg * ∑ k : Fin K, (b k) ^ 2 ≤ adaptiveControlCost Φ_target Z Ψ lam_reg a b := by
  rw [adaptiveControlCost_def]
  have hint : 0 ≤ (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (adaptiveWavefrontError Φ_target Z Ψ a b r) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hreg : 0 ≤ lam_reg * ∑ k : Fin K, (b k) ^ 2 :=
    mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨add_nonneg hint hreg, le_add_of_nonneg_left hint⟩

private lemma diskInner_sum_mul {N : ℕ} (c : Fin N → ℝ)
    {F : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Metric.ball 0 1)))
    (hg : MemLp g 2 (volume.restrict (Metric.ball 0 1))) :
    (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∑ i : Fin N, c i * F i r) * g r =
      ∑ i : Fin N, c i * ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F i r * g r) := by
  have hint : ∀ i, Integrable (fun r ↦ c i * (F i r * g r))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := fun i ↦
    ((hF i).integrable_mul hg).const_mul (c i)
  have h1 : (fun r ↦ (∑ i : Fin N, c i * F i r) * g r) =
      fun r ↦ ∑ i : Fin N, c i * (F i r * g r) := funext fun r ↦ by
    simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, integral_finsetSum Finset.univ fun i _ ↦ hint i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]; ring

private lemma diskInner_sum_sq {N : ℕ} (c : Fin N → ℝ) {F : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Metric.ball 0 1)))
    (hFF : ∀ i₁ i₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F i₁ r * F i₂ r = if i₁ = i₂ then 1 else 0) :
    (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∑ i : Fin N, c i * F i r) ^ 2 = ∑ i : Fin N, c i ^ 2 := by
  classical
  have hsum : MemLp (fun r ↦ ∑ j : Fin N, c j * F j r) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hF j).const_mul (c j)
  rw [show (fun r ↦ (∑ i : Fin N, c i * F i r) ^ 2) =
      fun r ↦ (∑ i : Fin N, c i * F i r) * (∑ j : Fin N, c j * F j r) from funext fun _ ↦ sq _,
    diskInner_sum_mul c hF hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : ∀ r, F i r * (∑ j : Fin N, c j * F j r) = (∑ j : Fin N, c j * F j r) * F i r :=
    fun r ↦ mul_comm _ _
  have hrow : ∀ j, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F j r * F i r = if i = j then 1 else 0 := fun j ↦ by
    simpa [mul_comm, eq_comm] using hFF i j
  simp_rw [hsym, diskInner_sum_mul c hF (hF i), hrow]
  simp [sq]

private lemma diskInner_sub_decomp_sq {M K : ℕ} {Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ} {Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΦ : MemLp Φ_target 2 (volume.restrict (Metric.ball 0 1)))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict (Metric.ball 0 1)))
    (hΨ : ∀ k, MemLp (Ψ k) 2 (volume.restrict (Metric.ball 0 1)))
    (hZZ : ∀ j₁ j₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j₁ r * Z j₂ r = if j₁ = j₂ then 1 else 0)
    (hΨΨ : ∀ k₁ k₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ψ k₁ r * Ψ k₂ r = if k₁ = k₂ then 1 else 0)
    (hZΨ : ∀ j k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j r * Ψ k r = 0) (a : Fin M → ℝ) (b : Fin K → ℝ) :
    ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (adaptiveWavefrontError Φ_target Z Ψ a b r) ^ 2) =
      ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r ^ 2) -
        2 * (∑ j : Fin M, a j * ((1 / Real.pi) *
          ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Z j r) +
             ∑ k : Fin K, b k * ((1 / Real.pi) *
          ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Ψ k r)) +
        (∑ j : Fin M, a j ^ 2 + ∑ k : Fin K, b k ^ 2) := by
  let μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun r ↦ ∑ j : Fin M, a j * Z j r
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun r ↦ ∑ k : Fin K, b k * Ψ k r
  have hu : MemLp u 2 μ := memLp_finsetSum Finset.univ fun j _ ↦ (hZ j).const_mul (a j)
  have hv : MemLp v 2 μ := memLp_finsetSum Finset.univ fun k _ ↦ (hΨ k).const_mul (b k)
  have hΦ2 : Integrable (fun r ↦ Φ_target r ^ 2) μ := by
    simp_rw [sq]; exact hΦ.integrable_mul hΦ
  have hu2 : Integrable (fun r ↦ u r ^ 2) μ := by
    simp_rw [sq]; exact hu.integrable_mul hu
  have hv2 : Integrable (fun r ↦ v r ^ 2) μ := by
    simp_rw [sq]; exact hv.integrable_mul hv
  have hΦu : Integrable (fun r ↦ Φ_target r * u r) μ := hΦ.integrable_mul hu
  have hΦv : Integrable (fun r ↦ Φ_target r * v r) μ := hΦ.integrable_mul hv
  have huv : Integrable (fun r ↦ u r * v r) μ := hu.integrable_mul hv
  have hΦuv : Integrable (fun r ↦ Φ_target r * u r + Φ_target r * v r) μ := hΦu.add hΦv
  have h2Φuv : Integrable (fun r ↦ 2 * (Φ_target r * u r + Φ_target r * v r)) μ := hΦuv.const_mul 2
  have h2uv : Integrable (fun r ↦ 2 * (u r * v r)) μ := huv.const_mul 2
  have hu2v : Integrable (fun r ↦ u r ^ 2 + 2 * (u r * v r)) μ := hu2.add h2uv
  have huv0 : (1 / Real.pi) *
      ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u r * v r = 0 := by
    rw [diskInner_sum_mul a hZ hv]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcomm : ∀ r, Z j r * v r = (∑ k : Fin K, b k * Ψ k r) * Z j r := fun r ↦ mul_comm _ _
    have hPsiZ : ∀ k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Ψ k r * Z j r = 0 := fun k ↦ by simpa [mul_comm] using hZΨ j k
    simp_rw [hcomm, diskInner_sum_mul b hΨ (hZ j), hPsiZ, mul_zero,
      Finset.sum_const_zero, mul_zero]
  have heq : (fun r ↦ (adaptiveWavefrontError Φ_target Z Ψ a b r) ^ 2) =
      fun r ↦ Φ_target r ^ 2 - 2 * (Φ_target r * u r + Φ_target r * v r) +
        (u r ^ 2 + 2 * (u r * v r) + v r ^ 2) := funext fun r ↦ by
    simp only [adaptiveWavefrontError_apply, adaptiveWavefrontDecomp_apply, u, v]; ring
  have hL : Integrable (fun r ↦ Φ_target r ^ 2 - 2 * (Φ_target r * u r + Φ_target r * v r)) μ :=
    hΦ2.sub h2Φuv
  have hR : Integrable (fun r ↦ u r ^ 2 + 2 * (u r * v r) + v r ^ 2) μ := hu2v.add hv2
  rw [heq, integral_add hL hR, integral_sub hΦ2 h2Φuv,
    integral_const_mul, integral_add hΦu hΦv, integral_add hu2v hv2, integral_add hu2 h2uv,
    integral_const_mul, mul_add, mul_sub, mul_left_comm (1 / Real.pi) 2, mul_add (1 / Real.pi),
    mul_add 2, mul_add (1 / Real.pi), mul_add (1 / Real.pi), mul_left_comm (1 / Real.pi) 2,
    show (1 / Real.pi) * ∫ r in Metric.ball 0 1, Φ_target r * u r =
        (1 / Real.pi) * ∫ r in Metric.ball 0 1, u r * Φ_target r from by simp_rw [mul_comm],
    diskInner_sum_mul a hZ hΦ,
    show (1 / Real.pi) * ∫ r in Metric.ball 0 1, Φ_target r * v r =
        (1 / Real.pi) * ∫ r in Metric.ball 0 1, v r * Φ_target r from by simp_rw [mul_comm],
    diskInner_sum_mul b hΨ hΦ, huv0, diskInner_sum_sq a hZ hZZ, diskInner_sum_sq b hΨ hΨΨ]
  simp_rw [mul_comm (Z _ _) (Φ_target _), mul_comm (Ψ _ _) (Φ_target _)]; ring

/-- Completed-square decomposition of `adaptiveControlCost` for a finite orthonormal basis
`(Z, Ψ)` on the unit disk. -/
theorem adaptiveControlCost_eq_completedSquare {M K : ℕ}
    {Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΦ : MemLp Φ_target 2 (volume.restrict (Metric.ball 0 1)))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict (Metric.ball 0 1)))
    (hΨ : ∀ k, MemLp (Ψ k) 2 (volume.restrict (Metric.ball 0 1)))
    (hZZ : ∀ j₁ j₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j₁ r * Z j₂ r = if j₁ = j₂ then 1 else 0)
    (hΨΨ : ∀ k₁ k₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ψ k₁ r * Ψ k₂ r = if k₁ = k₂ then 1 else 0)
    (hZΨ : ∀ j k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j r * Ψ k r = 0)
    {lam_reg : ℝ} (hlam : 1 + lam_reg ≠ 0) (a : Fin M → ℝ) (b : Fin K → ℝ) :
    let aStar : Fin M → ℝ := fun j ↦ (1 / Real.pi) *
      ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Z j r
    let bStar : Fin K → ℝ := fun k ↦ ((1 / Real.pi) *
      ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Ψ k r) / (1 + lam_reg)
    adaptiveControlCost Φ_target Z Ψ lam_reg a b =
      adaptiveControlCost Φ_target Z Ψ lam_reg aStar bStar +
        (∑ j : Fin M, (a j - aStar j) ^ 2 + (1 + lam_reg) * ∑ k : Fin K, (b k - bStar k) ^ 2) := by
  dsimp only
  let αj : Fin M → ℝ := fun j ↦ (1 / Real.pi) *
    ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Z j r
  let βk : Fin K → ℝ := fun k ↦ (1 / Real.pi) *
    ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Ψ k r
  rw [adaptiveControlCost_def Φ_target Z Ψ lam_reg a b,
    adaptiveControlCost_def Φ_target Z Ψ lam_reg αj (fun k ↦ βk k / (1 + lam_reg)),
    diskInner_sub_decomp_sq hΦ hZ hΨ hZZ hΨΨ hZΨ a b,
    diskInner_sub_decomp_sq hΦ hZ hΨ hZZ hΨΨ hZΨ αj (fun k ↦ βk k / (1 + lam_reg))]
  have hA : ∑ j : Fin M, (a j - αj j) ^ 2 =
      ∑ j : Fin M, a j ^ 2 - 2 * ∑ j : Fin M, a j * αj j + ∑ j : Fin M, αj j ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmul : ∑ x : Fin M, 2 * a x * αj x = 2 * ∑ x : Fin M, a x * αj x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hB : (1 + lam_reg) * ∑ k : Fin K, (b k - βk k / (1 + lam_reg)) ^ 2 =
      (1 + lam_reg) * ∑ k : Fin K, b k ^ 2 - 2 * ∑ k : Fin K, b k * βk k +
        (1 + lam_reg) * ∑ k : Fin K, (βk k / (1 + lam_reg)) ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ k : Fin K, (1 + lam_reg) * (b k - βk k / (1 + lam_reg)) ^ 2 =
        (1 + lam_reg) * b k ^ 2 - 2 * (b k * βk k) +
          (1 + lam_reg) * (βk k / (1 + lam_reg)) ^ 2 from fun k ↦ by field_simp [hlam]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hstar_simp : 2 * ∑ k : Fin K, (βk k / (1 + lam_reg)) * βk k =
      2 * ((1 + lam_reg) * ∑ k : Fin K, (βk k / (1 + lam_reg)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hlam]
  have hα_sq : ∑ j : Fin M, αj j * αj j = ∑ j : Fin M, αj j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq (αj j)).symm
  have hcb_b : (1 + lam_reg) * ∑ k : Fin K, b k ^ 2 =
      ∑ k : Fin K, b k ^ 2 + lam_reg * ∑ k : Fin K, b k ^ 2 := by ring
  have hcb_s : (1 + lam_reg) * ∑ k : Fin K, (βk k / (1 + lam_reg)) ^ 2 =
      ∑ k : Fin K, (βk k / (1 + lam_reg)) ^ 2 +
        lam_reg * ∑ k : Fin K, (βk k / (1 + lam_reg)) ^ 2 := by ring
  dsimp only [αj, βk] at hA hB hstar_simp hα_sq hcb_s
  dsimp only [αj, βk]
  linarith

private lemma quadCost_minimizer_iff {M K : ℕ} {J : (Fin M → ℝ) → (Fin K → ℝ) → ℝ}
    {aStar : Fin M → ℝ} {bStar : Fin K → ℝ} {c : ℝ} (hc : 0 < c)
    (hJ : ∀ a b, J a b = J aStar bStar +
      (∑ j : Fin M, (a j - aStar j) ^ 2 + c * ∑ k : Fin K, (b k - bStar k) ^ 2))
    (a : Fin M → ℝ) (b : Fin K → ℝ) :
    (∀ a' b', J a b ≤ J a' b') ↔ a = aStar ∧ b = bStar := by
  constructor
  · intro hmin
    have hle := hmin aStar bStar
    rw [hJ a b] at hle
    have hA : ∑ j : Fin M, (a j - aStar j) ^ 2 = 0 := by
      have ha_nn : 0 ≤ ∑ j : Fin M, (a j - aStar j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb_nn : 0 ≤ c * ∑ k : Fin K, (b k - bStar k) ^ 2 :=
        mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hB : ∑ k : Fin K, (b k - bStar k) ^ 2 = 0 := by
      have hb_nn : 0 ≤ ∑ k : Fin K, (b k - bStar k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hA hB
    exact ⟨funext fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hA j (Finset.mem_univ j))),
      funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hB k (Finset.mem_univ k)))⟩
  · rintro ⟨rfl, rfl⟩ a' b'
    rw [hJ a' b']
    exact le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

private lemma quadCost_strictConvex {M K : ℕ} {J : (Fin M → ℝ) → (Fin K → ℝ) → ℝ}
    {aStar : Fin M → ℝ} {bStar : Fin K → ℝ} {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t < 1)
    (hJ : ∀ a b, J a b = J aStar bStar +
      (∑ j : Fin M, (a j - aStar j) ^ 2 + c * ∑ k : Fin K, (b k - bStar k) ^ 2))
    {a₁ a₂ : Fin M → ℝ} {b₁ b₂ : Fin K → ℝ} (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    J (fun j ↦ (1 - t) * a₁ j + t * a₂ j) (fun k ↦ (1 - t) * b₁ k + t * b₂ k) <
      (1 - t) * J a₁ b₁ + t * J a₂ b₂ := by
  rw [hJ a₁ b₁, hJ a₂ b₂, hJ _ _]
  have hgapA : (1 - t) * ∑ j : Fin M, (a₁ j - aStar j) ^ 2 +
      t * ∑ j : Fin M, (a₂ j - aStar j) ^ 2 -
      ∑ j : Fin M, ((1 - t) * a₁ j + t * a₂ j - aStar j) ^ 2 =
      t * (1 - t) * ∑ j : Fin M, (a₁ j - a₂ j) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgapB : (1 - t) * (c * ∑ k : Fin K, (b₁ k - bStar k) ^ 2) +
      t * (c * ∑ k : Fin K, (b₂ k - bStar k) ^ 2) -
      c * ∑ k : Fin K, ((1 - t) * b₁ k + t * b₂ k - bStar k) ^ 2 =
      t * (1 - t) * c * ∑ k : Fin K, (b₁ k - b₂ k) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpos : 0 < t * (1 - t) * ∑ j : Fin M, (a₁ j - a₂ j) ^ 2 +
      t * (1 - t) * c * ∑ k : Fin K, (b₁ k - b₂ k) ^ 2 := by
    have ht1p : 0 < 1 - t := sub_pos.mpr ht1
    have hnnA : 0 ≤ ∑ j : Fin M, (a₁ j - a₂ j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnnB : 0 ≤ ∑ k : Fin K, (b₁ k - b₂ k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases hne with ha | hb
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
      have hja : 0 < ∑ j : Fin M, (a₁ j - a₂ j) ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
      nlinarith [mul_pos ht0 ht1p, mul_nonneg (mul_nonneg (mul_pos ht0 ht1p).le hc.le) hnnB]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
      have hjb : 0 < ∑ k : Fin K, (b₁ k - b₂ k) ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
      nlinarith [mul_pos (mul_pos ht0 ht1p) hc, mul_nonneg (mul_pos ht0 ht1p).le hnnA]
  linarith

private lemma quadCost_firstOrder_iff {M K : ℕ} {J : (Fin M → ℝ) → (Fin K → ℝ) → ℝ}
    {aStar : Fin M → ℝ} {bStar : Fin K → ℝ} {c : ℝ} (hc : 0 < c)
    (hJ : ∀ a b, J a b = J aStar bStar +
      (∑ j : Fin M, (a j - aStar j) ^ 2 + c * ∑ k : Fin K, (b k - bStar k) ^ 2))
    (a : Fin M → ℝ) (b : Fin K → ℝ) :
    (∀ (δa : Fin M → ℝ) (δb : Fin K → ℝ), HasDerivAt (fun t : ℝ ↦
        J (fun j ↦ a j + t * δa j) (fun k ↦ b k + t * δb k)) 0 0) ↔ a = aStar ∧ b = bStar := by
  have hderiv : ∀ (δa : Fin M → ℝ) (δb : Fin K → ℝ), HasDerivAt (fun t : ℝ ↦
      J (fun j ↦ a j + t * δa j) (fun k ↦ b k + t * δb k))
      (2 * (∑ j : Fin M, (a j - aStar j) * δa j + c * ∑ k : Fin K, (b k - bStar k) * δb k)) 0 := by
    intro δa δb
    have hpoly : (fun t : ℝ ↦ J (fun j ↦ a j + t * δa j) (fun k ↦ b k + t * δb k)) =
        fun t : ℝ ↦ J a b + 2 * (∑ j : Fin M, (a j - aStar j) * δa j +
          c * ∑ k : Fin K, (b k - bStar k) * δb k) * t +
          (∑ j : Fin M, δa j ^ 2 + c * ∑ k : Fin K, δb k ^ 2) * t ^ 2 := by
      ext t; rw [hJ _ _, hJ a b]
      have hA : ∑ j : Fin M, (a j + t * δa j - aStar j) ^ 2 =
          ∑ j : Fin M, (a j - aStar j) ^ 2 + 2 * (∑ j : Fin M, (a j - aStar j) * δa j) * t +
            (∑ j : Fin M, δa j ^ 2) * t ^ 2 := by
        simp_rw [show ∀ j, (a j + t * δa j - aStar j) ^ 2 =
            (a j - aStar j) ^ 2 + 2 * ((a j - aStar j) * δa j) * t + δa j ^ 2 * t ^ 2 by
          intro j; ring, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hB : ∑ k : Fin K, (b k + t * δb k - bStar k) ^ 2 =
          ∑ k : Fin K, (b k - bStar k) ^ 2 + 2 * (∑ k : Fin K, (b k - bStar k) * δb k) * t +
            (∑ k : Fin K, δb k ^ 2) * t ^ 2 := by
        simp_rw [show ∀ k, (b k + t * δb k - bStar k) ^ 2 =
            (b k - bStar k) ^ 2 + 2 * ((b k - bStar k) * δb k) * t + δb k ^ 2 * t ^ 2 by
          intro k; ring, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hA, hB]; ring
    rw [hpoly]
    have hd1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (∑ j : Fin M, (a j - aStar j) * δa j +
      c * ∑ k : Fin K, (b k - bStar k) * δb k))).const_add (J a b)
    have hd2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      (∑ j : Fin M, δa j ^ 2 + c * ∑ k : Fin K, δb k ^ 2))
    convert hd1.add hd2 using 1 <;> first | rfl | simp
  constructor
  · intro h0
    have hdir : ∀ (δa : Fin M → ℝ) (δb : Fin K → ℝ), 2 * (∑ j : Fin M, (a j - aStar j) * δa j +
        c * ∑ k : Fin K, (b k - bStar k) * δb k) = 0 :=
      fun δa δb ↦ (hderiv δa δb).unique (h0 δa δb)
    have ha : a = aStar := funext fun j ↦ by
      have h := hdir (fun j' ↦ a j' - aStar j') 0
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at h
      have hsq : ∑ j' : Fin M, (a j' - aStar j') ^ 2 = 0 := by simpa only [sq] using h
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j)))
    have hb : b = bStar := funext fun k ↦ by
      have h := hdir 0 (fun k' ↦ b k' - bStar k')
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_eq_zero,
        OfNat.ofNat_ne_zero, hc.ne', false_or] at h
      have hsq : ∑ k' : Fin K, (b k' - bStar k') ^ 2 = 0 := by simpa only [sq] using h
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k)))
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩ δa δb; simpa using hderiv δa δb

/-- **Unique global minimizer** of `adaptiveControlCost` when `-1 < lam_reg`. -/
theorem adaptiveControlCost_minimizer_iff {M K : ℕ}
    {Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΦ : MemLp Φ_target 2 (volume.restrict (Metric.ball 0 1)))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict (Metric.ball 0 1)))
    (hΨ : ∀ k, MemLp (Ψ k) 2 (volume.restrict (Metric.ball 0 1)))
    (hZZ : ∀ j₁ j₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j₁ r * Z j₂ r = if j₁ = j₂ then 1 else 0)
    (hΨΨ : ∀ k₁ k₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ψ k₁ r * Ψ k₂ r = if k₁ = k₂ then 1 else 0)
    (hZΨ : ∀ j k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j r * Ψ k r = 0)
    {lam_reg : ℝ} (hlam : -1 < lam_reg) (a : Fin M → ℝ) (b : Fin K → ℝ) :
    (∀ a' b', adaptiveControlCost Φ_target Z Ψ lam_reg a b ≤
        adaptiveControlCost Φ_target Z Ψ lam_reg a' b') ↔
      (a = fun j ↦ (1 / Real.pi) *
        ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Z j r) ∧
      (b = fun k ↦ ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Φ_target r * Ψ k r) / (1 + lam_reg)) :=
  quadCost_minimizer_iff (by linarith)
    (fun a' b' ↦ adaptiveControlCost_eq_completedSquare hΦ hZ hΨ hZZ hΨΨ hZΨ (by linarith) a' b')
    a b

/-- **Strict convexity** of `adaptiveControlCost` for `-1 < lam_reg` on an orthonormal basis. -/
theorem adaptiveControlCost_strictConvex {M K : ℕ}
    {Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΦ : MemLp Φ_target 2 (volume.restrict (Metric.ball 0 1)))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict (Metric.ball 0 1)))
    (hΨ : ∀ k, MemLp (Ψ k) 2 (volume.restrict (Metric.ball 0 1)))
    (hZZ : ∀ j₁ j₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j₁ r * Z j₂ r = if j₁ = j₂ then 1 else 0)
    (hΨΨ : ∀ k₁ k₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ψ k₁ r * Ψ k₂ r = if k₁ = k₂ then 1 else 0)
    (hZΨ : ∀ j k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j r * Ψ k r = 0)
    {lam_reg t : ℝ} (hlam : -1 < lam_reg) (ht0 : 0 < t) (ht1 : t < 1)
    {a₁ a₂ : Fin M → ℝ} {b₁ b₂ : Fin K → ℝ} (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    adaptiveControlCost Φ_target Z Ψ lam_reg
        (fun j ↦ (1 - t) * a₁ j + t * a₂ j) (fun k ↦ (1 - t) * b₁ k + t * b₂ k) <
      (1 - t) * adaptiveControlCost Φ_target Z Ψ lam_reg a₁ b₁ +
        t * adaptiveControlCost Φ_target Z Ψ lam_reg a₂ b₂ :=
  quadCost_strictConvex (by linarith) ht0 ht1
    (fun a' b' ↦ adaptiveControlCost_eq_completedSquare hΦ hZ hΨ hZZ hΨΨ hZΨ (by linarith) a' b')
    hne

/-- **First-order directional optimality**: all directional derivatives vanish at `(a, b)` iff
`(a, b)` equals the unique minimizer `(a★, b★)`. -/
theorem adaptiveControlCost_firstOrder_iff {M K : ℕ}
    {Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ} {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : Fin K → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΦ : MemLp Φ_target 2 (volume.restrict (Metric.ball 0 1)))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict (Metric.ball 0 1)))
    (hΨ : ∀ k, MemLp (Ψ k) 2 (volume.restrict (Metric.ball 0 1)))
    (hZZ : ∀ j₁ j₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j₁ r * Z j₂ r = if j₁ = j₂ then 1 else 0)
    (hΨΨ : ∀ k₁ k₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ψ k₁ r * Ψ k₂ r = if k₁ = k₂ then 1 else 0)
    (hZΨ : ∀ j k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j r * Ψ k r = 0)
    {lam_reg : ℝ} (hlam : -1 < lam_reg) (a : Fin M → ℝ) (b : Fin K → ℝ) :
    (∀ (δa : Fin M → ℝ) (δb : Fin K → ℝ), HasDerivAt (fun t : ℝ ↦
        adaptiveControlCost Φ_target Z Ψ lam_reg (fun j ↦ a j + t * δa j)
          (fun k ↦ b k + t * δb k)) 0 0) ↔
      (a = fun j ↦ (1 / Real.pi) *
        ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ_target r * Z j r) ∧
      (b = fun k ↦ ((1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Φ_target r * Ψ k r) / (1 + lam_reg)) :=
  quadCost_firstOrder_iff (by linarith)
    (fun a' b' ↦ adaptiveControlCost_eq_completedSquare hΦ hZ hΨ hZZ hΨΨ hZΨ (by linarith) a' b')
    a b

/-- **Non-vacuity witness**: disjoint valid Zernike modes `(Z_1^1, Z_2^0)` satisfy every
integrability and orthonormality hypothesis of `adaptiveControlCost_minimizer_iff`. -/
theorem adaptiveControlCost_zernike_basis_witness {lam_reg : ℝ} (hlam : -1 < lam_reg)
    (Φ_target : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : MemLp Φ_target 2 (volume.restrict (Metric.ball 0 1))) :
    let Z : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Polynomial.zernikeDisk 1 1
    let Ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Polynomial.zernikeDisk 2 0
    ∃ a b, ∀ a' b', adaptiveControlCost Φ_target Z Ψ lam_reg a b ≤
      adaptiveControlCost Φ_target Z Ψ lam_reg a' b' := by
  intro Z Ψ
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨by simp [volume_ball_unit]⟩
  have hZ : ∀ j, MemLp (Z j) 2 (volume.restrict (Metric.ball 0 1)) := fun _ ↦
    MemLp.of_bound (Polynomial.continuous_zernikeDisk 1 1).aestronglyMeasurable
      (Polynomial.zernikeNormConst 1 1) (ae_restrict_of_forall_mem measurableSet_ball fun _ hx ↦ by
        rw [Real.norm_eq_abs]
        exact Polynomial.abs_zernikeDisk_le 1 1 (Metric.ball_subset_closedBall hx))
  have hΨ : ∀ k, MemLp (Ψ k) 2 (volume.restrict (Metric.ball 0 1)) := fun _ ↦
    MemLp.of_bound (Polynomial.continuous_zernikeDisk 2 0).aestronglyMeasurable
      (Polynomial.zernikeNormConst 2 0) (ae_restrict_of_forall_mem measurableSet_ball fun _ hx ↦ by
        rw [Real.norm_eq_abs]
        exact Polynomial.abs_zernikeDisk_le 2 0 (Metric.ball_subset_closedBall hx))
  have hZZ : ∀ j₁ j₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j₁ r * Z j₂ r = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
    rw [Subsingleton.elim j₁ j₂]; simp only [↓reduceIte]
    simpa using Polynomial.integral_zernikeDisk_mul (n := 1) (n' := 1) (m := 1) (m' := 1)
      (by decide) (by decide) (by decide) (by decide)
  have hΨΨ : ∀ k₁ k₂, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ψ k₁ r * Ψ k₂ r = if k₁ = k₂ then 1 else 0 := fun k₁ k₂ ↦ by
    rw [Subsingleton.elim k₁ k₂]; simp only [↓reduceIte]
    simpa using Polynomial.integral_zernikeDisk_mul (n := 2) (n' := 2) (m := 0) (m' := 0)
      (by decide) (by decide) (by decide) (by decide)
  have hZΨ : ∀ j k, (1 / Real.pi) * ∫ r in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j r * Ψ k r = 0 := fun _ _ ↦
    Polynomial.integral_zernikeDisk_mul_eq_zero (by decide : (1, (1 : ℤ)) ≠ (2, (0 : ℤ)))
  exact ⟨_, _, (adaptiveControlCost_minimizer_iff hΦ hZ hΨ hZZ hΨΨ hZΨ hlam _ _).mpr ⟨rfl, rfl⟩⟩

end AdaptiveControl

end Papers.arxiv_2506_16847
