module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability",
   arXiv:2511.12803 (v1), https://arxiv.org/abs/2511.12803. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_12803.KnownDistributions
public import Papers.arxiv_2511_12803.LatencyLowerBound
public import Papers.arxiv_2511_12803.UnknownDistributions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Canonical Gaussian Bridges, Downsampled GLR Detector, and Benchmark Verification

This module formalizes, under standard Lean axioms, canonical bridges between the univariate
Gaussian density model and `ProbabilityTheory.gaussianReal`, the windowed/downsampled GLR change
detector from the simulation study, concrete Gaussian counterexamples to the un-ceiled and
boundary-window inequalities noted in `README.md#formalization-notes`, and joint instantiation of
the paper's main
theorems on the unit-variance Gaussian shift benchmark `N(0, 1) → N(1, 1)`.

## Main declarations

* `Papers.«arxiv-2511.12803».gaussianDensity_eq_gaussianPDFReal`,
  `Papers.«arxiv-2511.12803».densityMeasure_gaussianDensity_eq_gaussianReal`,
  `Papers.«arxiv-2511.12803».isPositiveDensity_gaussianDensity`,
  `Papers.«arxiv-2511.12803».hasSubgaussianMGF_gaussianDensity`,
  `Papers.«arxiv-2511.12803».klDivergenceDensity_gaussianDensity`,
  `Papers.«arxiv-2511.12803».toReal_klDiv_gaussianReal`,
  `Papers.«arxiv-2511.12803».kConst_gaussianDensity`, and
  `Papers.«arxiv-2511.12803».llrNegCGF_gaussianDensity`: canonical `gaussianReal` and `klDiv`
  bridges and closed-form Gaussian divergence/CGF identities.
* `Papers.«arxiv-2511.12803».glrProfileRatio_eq_biSup`,
  `Papers.«arxiv-2511.12803».downsampledGlrStat`,
  `Papers.«arxiv-2511.12803».downsampledGlrStoppingTime`,
  `Papers.«arxiv-2511.12803».isStoppingTime_downsampledGlrStoppingTime`,
  `Papers.«arxiv-2511.12803».downsampledGlr_false_alarm_le`, and
  `Papers.«arxiv-2511.12803».downsampledGlr_latency_le`: double-supremum profile identity and
  windowed GLR detector guarantees.
* `Papers.«arxiv-2511.12803».tvtCusum_latency_not_le_unceiled`,
  `Papers.«arxiv-2511.12803».tvtSr_latency_not_le_unceiled`,
  `Papers.«arxiv-2511.12803».glr_boundary_window_denom_zero_and_not_le`, and
  `Papers.«arxiv-2511.12803».gsr_boundary_window_denom_zero_and_not_le`: Gaussian counterexamples
  documenting the `Nat.ceil` and strict pre-change window repairs.
* `Papers.«arxiv-2511.12803».section5_gaussian_benchmark_divergences` and
  `Papers.«arxiv-2511.12803».section5_gaussian_benchmark_nonvacuous`: joint benchmark verification
  for `N(0, 1) → N(1, 1)` at `δ_F = δ_D = 1 / 100`.

## Source correspondence

* Section 4.2 (`\label{sec:pre-post-unknown}`, lines 373, 410) and Section 5 (`\label{sec:sim}`,
  lines 508–523, `\label{eq:GLR_stat_pre-post-unknown-down}`,
  `\label{eq:GLR_tau_pre-post-unknown-down}`): double-supremum profile likelihood identity,
  downsampled GLR detector `G'_n` and `τ'_GLR`, and `N(0, 1) → N(1, 1)` benchmark instantiation.

## Formalization notes

* Provides compiling standard-Lean-axioms Gaussian counterexamples for the un-ceiled CGF infimum in
  Equation (18) (`\label{eq:latency_pre-post-known}`, `main.tex:268`) and the boundary equality
  `m = (8 σ² / Δ²) β(T, δ_F)` in Equations (29)–(30) (`\label{eq:m}`, `\label{eq:d}`,
  `main.tex:443,449`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_12803

open Asymptotics Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Canonical Bridges to `ProbabilityTheory.gaussianReal` and Closed-Form Moments -/

/-- Equivalence between `gaussianDensity σ μ` and `ProbabilityTheory.gaussianPDFReal`. -/
theorem gaussianDensity_eq_gaussianPDFReal (σ μ x : ℝ) :
    gaussianDensity σ μ x = ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) x := by
  rw [gaussianDensity_def, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), one_div]

/-- For `0 < σ`, `densityMeasure volume (gaussianDensity σ μ)` coincides with
`ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))`. -/
theorem densityMeasure_gaussianDensity_eq_gaussianReal {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ) =
      ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2)) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  rw [densityMeasure_def, ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv]
  congr 1; ext x
  rw [ProbabilityTheory.gaussianPDF_def, gaussianDensity_eq_gaussianPDFReal]

/-- For `0 < σ`, `gaussianDensity σ μ` is a strictly positive probability density with respect to
Lebesgue measure on `ℝ`. -/
theorem isPositiveDensity_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    IsPositiveDensity (volume : Measure ℝ) (gaussianDensity σ μ) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have heq : gaussianDensity σ μ = ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) :=
    funext (gaussianDensity_eq_gaussianPDFReal σ μ)
  refine ⟨heq ▸ ProbabilityTheory.measurable_gaussianPDFReal μ _, gaussianDensity_pos hσ μ, ?_⟩
  rw [heq]
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one μ hv

/-- Centered observations under `densityMeasure volume (gaussianDensity σ μ)` are
`σ ^ 2`-sub-Gaussian with exact variance parameter `Real.toNNReal (σ ^ 2)`. -/
theorem hasSubgaussianMGF_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    HasSubgaussianMGF (fun x : ℝ ↦ x - μ) (Real.toNNReal (σ ^ 2))
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ)) := by
  rw [densityMeasure_gaussianDensity_eq_gaussianReal hσ μ]
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hid : HasLaw (fun x : ℝ ↦ x) (gaussianReal μ v) (gaussianReal μ v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw : HasLaw (fun x : ℝ ↦ x - μ) (gaussianReal 0 v) (gaussianReal μ v) := by
    simpa only [sub_self] using ProbabilityTheory.gaussianReal_sub_const hid μ
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← ProbabilityTheory.mgf_pos_iff, ProbabilityTheory.mgf_gaussianReal hlaw t]
    exact Real.exp_pos _
  · rw [ProbabilityTheory.mgf_gaussianReal hlaw t, zero_mul, zero_add]

/-- Distinct means yield non-a.e.-equal Gaussian densities with respect to Lebesgue measure. -/
theorem not_ae_eq_gaussianDensity {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (hne : μ₀ ≠ μ₁) :
    ¬ (gaussianDensity σ μ₁ =ᵐ[volume] gaussianDensity σ μ₀) := by
  intro hae
  have hmeas : densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁) =
      densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₀) := by
    rw [densityMeasure_def, densityMeasure_def]
    exact withDensity_congr_ae (hae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
  rw [densityMeasure_gaussianDensity_eq_gaussianReal hσ μ₁,
    densityMeasure_gaussianDensity_eq_gaussianReal hσ μ₀,
    ProbabilityTheory.gaussianReal_ext_iff] at hmeas
  exact hne hmeas.1.symm

/-- Pointwise affine formula for the log-likelihood ratio between `gaussianDensity σ μ₁` and
`gaussianDensity σ μ₀` when `0 < σ`. -/
theorem llr_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ x : ℝ) :
    llr (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) x =
      ((μ₁ - μ₀) / σ ^ 2) * (x - μ₁) + (μ₁ - μ₀) ^ 2 / (2 * σ ^ 2) := by
  rw [llr_apply, gaussianDensity_def, gaussianDensity_def]
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi * σ ^ 2)
  have hc : c ≠ 0 := by
    dsimp only [c]
    have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    exact (one_div_pos.mpr (Real.sqrt_pos.mpr hpi)).ne'
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, Real.log_exp]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2]
  ring

private lemma hasLaw_centered_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₁ : ℝ) :
    HasLaw (fun x : ℝ ↦ x - μ₁) (gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁)) := by
  rw [densityMeasure_gaussianDensity_eq_gaussianReal hσ μ₁]
  have hid : HasLaw (fun x : ℝ ↦ x) (gaussianReal μ₁ (Real.toNNReal (σ ^ 2)))
      (gaussianReal μ₁ (Real.toNNReal (σ ^ 2))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa only [sub_self] using ProbabilityTheory.gaussianReal_sub_const hid μ₁

/-- Integrability of the Gaussian log-likelihood ratio under the post-change Gaussian measure. -/
theorem integrable_llr_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ : ℝ) :
    Integrable (llr (gaussianDensity σ μ₀) (gaussianDensity σ μ₁))
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁)) := by
  rw [show llr (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) =
      fun x ↦ ((μ₁ - μ₀) / σ ^ 2) * (x - μ₁) + (μ₁ - μ₀) ^ 2 / (2 * σ ^ 2) from
    funext (llr_gaussianDensity hσ μ₀ μ₁)]
  have hf₁ := isPositiveDensity_gaussianDensity hσ μ₁
  have := hf₁.isProbabilityMeasure
  have hsub := hasSubgaussianMGF_gaussianDensity hσ μ₁
  exact (hsub.integrable.const_mul _).add (integrable_const _)

/-- Closed-form Kullback–Leibler divergence `D(N(μ₁, σ²) ‖ N(μ₀, σ²)) = (μ₁ - μ₀)² / (2 σ²)`. -/
theorem klDivergenceDensity_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ : ℝ) :
    klDivergenceDensity (volume : Measure ℝ) (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) =
      gaussianKL σ μ₁ μ₀ := by
  have hf₁ := isPositiveDensity_gaussianDensity hσ μ₁
  have := hf₁.isProbabilityMeasure
  rw [klDivergenceDensity_def, show llr (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) =
      fun x ↦ ((μ₁ - μ₀) / σ ^ 2) * (x - μ₁) + (μ₁ - μ₀) ^ 2 / (2 * σ ^ 2) from
    funext (llr_gaussianDensity hσ μ₀ μ₁)]
  have hcent_int : Integrable (fun x : ℝ ↦ x - μ₁)
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁)) :=
    (hasSubgaussianMGF_gaussianDensity hσ μ₁).integrable
  have hcent_zero : ∫ x : ℝ, (x - μ₁)
      ∂(densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁)) = 0 := by
    rw [densityMeasure_gaussianDensity_eq_gaussianReal hσ μ₁] at hcent_int ⊢
    have hid_int : Integrable (fun x : ℝ ↦ x) (gaussianReal μ₁ (Real.toNNReal (σ ^ 2))) :=
      (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_sub hid_int (integrable_const μ₁), ProbabilityTheory.integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul, sub_self]
  rw [integral_add (hcent_int.const_mul _) (integrable_const _), integral_const_mul, hcent_zero,
    mul_zero, zero_add, integral_const, probReal_univ, one_smul, gaussianKL_def]

/-- Bridge identifying `gaussianKL σ μ₁ μ₀` with `(InformationTheory.klDiv (gaussianReal μ₁ v)
(gaussianReal μ₀ v)).toReal` for `v = Real.toNNReal (σ ^ 2)`. -/
theorem toReal_klDiv_gaussianReal {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ : ℝ) :
    (InformationTheory.klDiv (gaussianReal μ₁ (Real.toNNReal (σ ^ 2)))
      (gaussianReal μ₀ (Real.toNNReal (σ ^ 2)))).toReal = gaussianKL σ μ₁ μ₀ := by
  rw [← densityMeasure_gaussianDensity_eq_gaussianReal hσ μ₁,
    ← densityMeasure_gaussianDensity_eq_gaussianReal hσ μ₀,
    toReal_klDiv_densityMeasure (isPositiveDensity_gaussianDensity hσ μ₀)
      (isPositiveDensity_gaussianDensity hσ μ₁),
    klDivergenceDensity_gaussianDensity hσ μ₀ μ₁]

/-- Integrability of the Gaussian likelihood ratio `f₁ / f₀` under `densityMeasure volume f₁` for
equal-variance Gaussians (`K < ∞`). -/
theorem integrable_lrRatio_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ : ℝ) :
    Integrable (lrRatio (gaussianDensity σ μ₀) (gaussianDensity σ μ₁))
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁)) := by
  have hf₀ := isPositiveDensity_gaussianDensity hσ μ₀
  have hf₁ := isPositiveDensity_gaussianDensity hσ μ₁
  have hexp_eq : lrRatio (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) =
      fun x ↦ Real.exp ((μ₁ - μ₀) ^ 2 / (2 * σ ^ 2)) *
        Real.exp (((μ₁ - μ₀) / σ ^ 2) * (x - μ₁)) := by
    ext x
    rw [← exp_llr hf₀ hf₁ x, llr_gaussianDensity hσ μ₀ μ₁, add_comm, Real.exp_add]
  rw [hexp_eq]
  exact ((hasSubgaussianMGF_gaussianDensity hσ μ₁).integrable_exp_mul _).const_mul _

/-- Closed-form second-moment divergence constant `K = (μ₁ - μ₀)² / σ²` for equal-variance
Gaussian densities. -/
theorem kConst_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ : ℝ) :
    kConst (volume : Measure ℝ) (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) =
      (μ₁ - μ₀) ^ 2 / σ ^ 2 := by
  have hf₀ := isPositiveDensity_gaussianDensity hσ μ₀
  have hf₁ := isPositiveDensity_gaussianDensity hσ μ₁
  have hlaw := hasLaw_centered_gaussianDensity hσ μ₁
  have hexp_eq : lrRatio (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) =
      fun x ↦ Real.exp ((μ₁ - μ₀) ^ 2 / (2 * σ ^ 2)) *
        Real.exp (((μ₁ - μ₀) / σ ^ 2) * (x - μ₁)) := by
    ext x
    rw [← exp_llr hf₀ hf₁ x, llr_gaussianDensity hσ μ₀ μ₁, add_comm, Real.exp_add]
  rw [kConst_def, hexp_eq, integral_const_mul]
  change Real.log (Real.exp ((μ₁ - μ₀) ^ 2 / (2 * σ ^ 2)) *
    ProbabilityTheory.mgf (fun x : ℝ ↦ x - μ₁)
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁)) ((μ₁ - μ₀) / σ ^ 2)) = _
  rw [ProbabilityTheory.mgf_gaussianReal hlaw, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ),
    ← Real.exp_add, Real.log_exp]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2]
  ring

/-- Closed-form reverse log-likelihood cumulant generating function
`Λ(θ) = -θ * (1 - θ) * (μ₁ - μ₀)² / (2 σ²)` for equal-variance Gaussian densities. -/
theorem llrNegCGF_gaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ₀ μ₁ θ : ℝ) :
    llrNegCGF (volume : Measure ℝ) (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) θ =
      -θ * (1 - θ) * (μ₁ - μ₀) ^ 2 / (2 * σ ^ 2) := by
  have hlaw := hasLaw_centered_gaussianDensity hσ μ₁
  have hpt : (fun x : ℝ ↦ Real.exp (θ * Real.log (gaussianDensity σ μ₀ x /
        gaussianDensity σ μ₁ x))) =
      fun x : ℝ ↦ Real.exp (-θ * (μ₁ - μ₀) ^ 2 / (2 * σ ^ 2)) *
        Real.exp ((-θ * (μ₁ - μ₀) / σ ^ 2) * (x - μ₁)) := by
    ext x
    have hlog : Real.log (gaussianDensity σ μ₀ x / gaussianDensity σ μ₁ x) =
        -llr (gaussianDensity σ μ₀) (gaussianDensity σ μ₁) x := by
      rw [llr_apply, ← inv_div, Real.log_inv]
    rw [hlog, llr_gaussianDensity hσ μ₀ μ₁, ← Real.exp_add]
    congr 1; ring
  rw [llrNegCGF_def, hpt, integral_const_mul]
  change Real.log (Real.exp (-θ * (μ₁ - μ₀) ^ 2 / (2 * σ ^ 2)) *
    ProbabilityTheory.mgf (fun x : ℝ ↦ x - μ₁)
      (densityMeasure (volume : Measure ℝ) (gaussianDensity σ μ₁))
      (-θ * (μ₁ - μ₀) / σ ^ 2)) = _
  rw [ProbabilityTheory.mgf_gaussianReal hlaw, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ),
    ← Real.exp_add, Real.log_exp]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2]
  ring

/-! ### Section 2: Double-Supremum Profile Identity and Downsampled GLR Detector -/

/-- Equivalence between the joint double-supremum profile likelihood ratio
`(⨆ μ₀', ⨆ μ₁', ∏_{1..k} f_{μ₀'} * ∏_{k+1..n} f_{μ₁'}) / ⨆ μ, ∏_{1..n} f_μ` and
`glrProfileRatio`. -/
theorem glrProfileRatio_eq_biSup {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    (k n : ℕ) (ω : Ω) :
    (⨆ μ₀' : ℝ, ⨆ μ₁' : ℝ,
      (∏ i ∈ Finset.Icc 1 k, gaussianDensity σ μ₀' (X i ω)) *
        (∏ i ∈ Finset.Icc (k + 1) n, gaussianDensity σ μ₁' (X i ω))) /
      (⨆ μ : ℝ, ∏ i ∈ Finset.Icc 1 n, gaussianDensity σ μ (X i ω)) =
      glrProfileRatio σ X k n ω := by
  rw [glrProfileRatio_def]
  congr 1
  let A : ℝ → ℝ := fun μ₀' ↦ ∏ i ∈ Finset.Icc 1 k, gaussianDensity σ μ₀' (X i ω)
  let B : ℝ → ℝ := fun μ₁' ↦ ∏ i ∈ Finset.Icc (k + 1) n, gaussianDensity σ μ₁' (X i ω)
  set μhat₁ := empiricalMean X 1 k ω
  set μhat₂ := empiricalMean X (k + 1) n ω
  have hA_max : (⨆ μ₀' : ℝ, A μ₀') = A μhat₁ := by
    dsimp only [A, μhat₁]
    rw [iSup_prod_Icc_gaussianDensity hσ X 1 k ω, prod_Icc_gaussianDensity]
  have hB_max : (⨆ μ₁' : ℝ, B μ₁') = B μhat₂ := by
    dsimp only [B, μhat₂]
    rw [iSup_prod_Icc_gaussianDensity hσ X (k + 1) n ω, prod_Icc_gaussianDensity]
  have hA_nn (μ₀' : ℝ) : 0 ≤ A μ₀' :=
    Finset.prod_nonneg fun _ _ ↦ gaussianDensity_nonneg _ _ _
  have hB_nn (μ₁' : ℝ) : 0 ≤ B μ₁' :=
    Finset.prod_nonneg fun _ _ ↦ gaussianDensity_nonneg _ _ _
  have hA_le (μ₀' : ℝ) : A μ₀' ≤ A μhat₁ := by
    rw [← hA_max]
    refine le_ciSup ⟨A μhat₁, ?_⟩ μ₀'
    rintro _ ⟨u, rfl⟩
    dsimp only [A, μhat₁]
    rw [prod_Icc_gaussianDensity, prod_Icc_gaussianDensity]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [sum_Icc_sq_sub_eq X 1 k u ω]
    have hnn : 0 ≤ ((k + 1 - 1 : ℕ) : ℝ) * (empiricalMean X 1 k ω - u) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hB_le (μ₁' : ℝ) : B μ₁' ≤ B μhat₂ := by
    rw [← hB_max]
    refine le_ciSup ⟨B μhat₂, ?_⟩ μ₁'
    rintro _ ⟨u, rfl⟩
    dsimp only [B, μhat₂]
    rw [prod_Icc_gaussianDensity, prod_Icc_gaussianDensity]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [sum_Icc_sq_sub_eq X (k + 1) n u ω]
    have hnn : 0 ≤ ((n + 1 - (k + 1) : ℕ) : ℝ) *
        (empiricalMean X (k + 1) n ω - u) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hA_max, hB_max]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun μ₀' ↦ ciSup_le fun μ₁' ↦ ?_
    exact mul_le_mul (hA_le μ₀') (hB_le μ₁') (hB_nn μ₁') (hA_nn μhat₁)
  · have hinner : A μhat₁ * B μhat₂ ≤ ⨆ μ₁' : ℝ, A μhat₁ * B μ₁' :=
      le_ciSup ⟨A μhat₁ * B μhat₂, by
        rintro _ ⟨μ₁', rfl⟩
        exact mul_le_mul_of_nonneg_left (hB_le μ₁') (hA_nn μhat₁)⟩ μhat₂
    refine hinner.trans (le_ciSup (f := fun μ₀' : ℝ ↦ ⨆ μ₁' : ℝ, A μ₀' * B μ₁')
      ⟨A μhat₁ * B μhat₂, ?_⟩ μhat₁)
    rintro _ ⟨μ₀', rfl⟩
    exact ciSup_le fun μ₁' ↦ mul_le_mul (hA_le μ₀') (hB_le μ₁') (hB_nn μ₁') (hA_nn μhat₁)

/-- Windowed (downsampled) GLR statistic `G'_n` taking the supremum over candidate splits in
`Finset.Icc (max 1 (n - w)) n` (`0` at `n = 0`). -/
noncomputable def downsampledGlrStat {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  if h : 1 ≤ n then
    (Finset.Icc (max 1 (n - w)) n).sup'
      ⟨n, Finset.mem_Icc.mpr ⟨max_le h (Nat.sub_le n w), le_rfl⟩⟩
      (fun k ↦ Real.log (glrProfileRatio σ X k n ω))
  else 0

/-- Definitional formula for `downsampledGlrStat`. -/
theorem downsampledGlrStat_def {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    downsampledGlrStat σ w X n ω =
      if h : 1 ≤ n then
        (Finset.Icc (max 1 (n - w)) n).sup'
          ⟨n, Finset.mem_Icc.mpr ⟨max_le h (Nat.sub_le n w), le_rfl⟩⟩
          (fun k ↦ Real.log (glrProfileRatio σ X k n ω))
      else 0 := by
  rfl

/-- At horizon `0`, `downsampledGlrStat σ w X 0 ω` vanishes. -/
@[simp] theorem downsampledGlrStat_zero {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    downsampledGlrStat σ w X 0 ω = 0 := by
  simp [downsampledGlrStat_def]

/-- Empirical-mean KL split representation of `downsampledGlrStat` for `0 < σ` and `1 ≤ n`. -/
theorem downsampledGlrStat_eq_sup_glrSplitStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (w : ℕ)
    (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    downsampledGlrStat σ w X n ω =
      (Finset.Icc (max 1 (n - w)) n).sup'
        ⟨n, Finset.mem_Icc.mpr ⟨max_le hn (Nat.sub_le n w), le_rfl⟩⟩
        (fun k ↦ glrSplitStat σ X k n ω) := by
  simp only [downsampledGlrStat_def, hn, ↓reduceDIte]
  refine Finset.sup'_congr _ rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hkn⟩
  rw [glrProfileRatio_def]
  exact log_glr_split_eq_gaussianKL hσ X ((le_max_left 1 (n - w)).trans hk_lo) hkn ω

/-- Pointwise inequality `downsampledGlrStat σ w X n ω ≤ glrStat σ X n ω`. -/
theorem downsampledGlrStat_le_glrStat {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : downsampledGlrStat σ w X n ω ≤ glrStat σ X n ω := by
  by_cases hn : 1 ≤ n
  · simp only [downsampledGlrStat_def, glrStat_def, hn, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hkn⟩
    exact Finset.le_sup' (fun j ↦ Real.log (glrProfileRatio σ X j n ω))
      (Finset.mem_Icc.mpr ⟨(le_max_left 1 (n - w)).trans hk_lo, hkn⟩)
  · simp [downsampledGlrStat_def, glrStat_def, hn]

/-- When `n ≤ w + 1`, `downsampledGlrStat σ w X n ω` agrees identically with `glrStat σ X n ω`. -/
theorem downsampledGlrStat_eq_glrStat_of_le {Ω : Type*} (σ : ℝ) {w n : ℕ} (hnw : n ≤ w + 1)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    downsampledGlrStat σ w X n ω = glrStat σ X n ω := by
  by_cases hn : 1 ≤ n
  · have hmax : max 1 (n - w) = 1 := max_eq_left (by omega)
    simp only [downsampledGlrStat_def, glrStat_def, hn, ↓reduceDIte, hmax]
  · simp [downsampledGlrStat_def, glrStat_def, hn]

/-- Stopping time `τ'_GLR` of the windowed/downsampled GLR test. -/
noncomputable def downsampledGlrStoppingTime {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ)
    (δ_F : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
    glrThreshold n δ_F ≤ downsampledGlrStat σ w X n ω}

/-- Definitional formula for `downsampledGlrStoppingTime`. -/
theorem downsampledGlrStoppingTime_def {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ) (δ_F : ℝ)
    (ω : Ω) :
    downsampledGlrStoppingTime σ w X δ_F ω =
      sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
        glrThreshold n δ_F ≤ downsampledGlrStat σ w X n ω} := by
  rfl

private lemma downsampledGlrStoppingTime_le_iff {Ω : Type*} (σ : ℝ) (w : ℕ) (X : ℕ → Ω → ℝ)
    (δ_F : ℝ) (T : ℕ) (ω : Ω) :
    downsampledGlrStoppingTime σ w X δ_F ω ≤ (T : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ glrThreshold n δ_F ≤ downsampledGlrStat σ w X n ω := by
  have hlt (t : WithTop ℕ) : t ≤ (T : WithTop ℕ) ↔ t < ((T + 1 : ℕ) : WithTop ℕ) := by
    cases t with
    | top => simp
    | coe m =>
      change (m : WithTop ℕ) ≤ (T : WithTop ℕ) ↔ (m : WithTop ℕ) < ((T + 1 : ℕ) : WithTop ℕ)
      norm_cast; omega
  rw [downsampledGlrStoppingTime_def, hlt, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨n, hn1, rfl, hP⟩, hn_lt⟩ ↦ ⟨n, hn1, by norm_cast at hn_lt; omega, hP⟩,
    fun ⟨n, hn1, hnT, hP⟩ ↦ ⟨(n : WithTop ℕ), ⟨n, hn1, rfl, hP⟩, by norm_cast; omega⟩⟩

/-- Pointwise dominance `glrStoppingTime σ X δ_F ω ≤ downsampledGlrStoppingTime σ w X δ_F ω`. -/
theorem glrStoppingTime_le_downsampledGlrStoppingTime {Ω : Type*} (σ : ℝ) (w : ℕ)
    (X : ℕ → Ω → ℝ) (δ_F : ℝ) (ω : Ω) :
    glrStoppingTime σ X δ_F ω ≤ downsampledGlrStoppingTime σ w X δ_F ω := by
  rw [glrStoppingTime_def, downsampledGlrStoppingTime_def]
  exact sInf_le_sInf fun _ ⟨n, hn1, htn, hle⟩ ↦
    ⟨n, hn1, htn, hle.trans (downsampledGlrStat_le_glrStat σ w X n ω)⟩

/-- For `0 < σ`, `downsampledGlrStoppingTime σ w obsCoord δ_F` is an `obsFiltration ℝ`-stopping
time. -/
theorem isStoppingTime_downsampledGlrStoppingTime {σ : ℝ} (hσ : 0 < σ) (w : ℕ) (δ_F : ℝ) :
    IsStoppingTime (obsFiltration ℝ)
      (downsampledGlrStoppingTime σ w (obsCoord (𝓧 := ℝ)) δ_F) := by
  intro T
  change MeasurableSet[obsFiltration ℝ T]
    {ω : ℕ → ℝ | downsampledGlrStoppingTime σ w (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)}
  have hmean {m k n : ℕ} (hm : 1 ≤ m) (hkn : k ≤ n) :
      Measurable[obsFiltration ℝ n] (empiricalMean (obsCoord (𝓧 := ℝ)) m k) := by
    rw [show empiricalMean (obsCoord (𝓧 := ℝ)) m k =
        fun ω : ℕ → ℝ ↦ (∑ i ∈ Finset.Icc m k, obsCoord i ω) / ((k + 1 - m : ℕ) : ℝ) from
      funext (empiricalMean_def _ m k)]
    exact (Finset.measurable_sum (Finset.Icc m k) fun i hi ↦ measurable_obsCoord_obsFiltration
      (hm.trans (Finset.mem_Icc.mp hi).1) ((Finset.mem_Icc.mp hi).2.trans hkn)).div_const _
  have hsplit {k n : ℕ} (hkn : k ≤ n) :
      Measurable[obsFiltration ℝ n] (glrSplitStat σ (obsCoord (𝓧 := ℝ)) k n) := by
    rw [show glrSplitStat σ (obsCoord (𝓧 := ℝ)) k n = fun ω : ℕ → ℝ ↦
        (k : ℝ) * ((empiricalMean obsCoord 1 k ω -
          empiricalMean obsCoord 1 n ω) ^ 2 / (2 * σ ^ 2)) +
        ((n - k : ℕ) : ℝ) * ((empiricalMean obsCoord (k + 1) n ω -
          empiricalMean obsCoord 1 n ω) ^ 2 / (2 * σ ^ 2)) by
      ext ω; rw [glrSplitStat_def, gaussianKL_def, gaussianKL_def]]
    have hm1n := hmean le_rfl (le_refl n)
    exact ((((hmean le_rfl hkn).sub hm1n).pow_const 2).div_const _).const_mul _ |>.add
      (((((hmean (Nat.le_add_left 1 k) (le_refl n)).sub hm1n).pow_const 2).div_const _).const_mul _)
  have hset :
      {ω : ℕ → ℝ | downsampledGlrStoppingTime σ w (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)} =
        ⋃ n ∈ Finset.Icc 1 T, ⋃ k ∈ Finset.Icc (max 1 (n - w)) n,
          {ω : ℕ → ℝ | glrThreshold n δ_F ≤ glrSplitStat σ (obsCoord (𝓧 := ℝ)) k n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, downsampledGlrStoppingTime_le_iff, Set.mem_iUnion,
      Finset.mem_Icc]
    refine ⟨?_, fun ⟨n, ⟨hn1, hnT⟩, k, hk, hle⟩ ↦ ⟨n, hn1, hnT, ?_⟩⟩
    · rintro ⟨n, hn1, hnT, hstat⟩
      rw [downsampledGlrStat_eq_sup_glrSplitStat hσ w _ hn1 ω] at hstat
      obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup'
        ⟨n, Finset.mem_Icc.mpr ⟨max_le hn1 (Nat.sub_le n w), le_rfl⟩⟩
        (fun j ↦ glrSplitStat σ obsCoord j n ω)
      exact ⟨n, ⟨hn1, hnT⟩, k, Finset.mem_Icc.mp hk_mem, hk_eq ▸ hstat⟩
    · rw [downsampledGlrStat_eq_sup_glrSplitStat hσ w _ hn1 ω]
      exact hle.trans (Finset.le_sup' (fun j ↦ glrSplitStat σ obsCoord j n ω)
        (Finset.mem_Icc.mpr hk))
  exact hset ▸ Finset.measurableSet_biUnion (Finset.Icc 1 T) fun n hn ↦
    Finset.measurableSet_biUnion (Finset.Icc (max 1 (n - w)) n) fun k hk ↦
      (obsFiltration ℝ).mono (Finset.mem_Icc.mp hn).2 _ (measurableSet_Ici.preimage
        (hsplit (Finset.mem_Icc.mp hk).2))

/-- Unconditional finite-horizon false-alarm bound `ℙ_∞(τ'_GLR ≤ T) ≤ δ_F` for the downsampled GLR
test with any window width `w : ℕ`. -/
theorem downsampledGlr_false_alarm_le {lam : Measure ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) {σ μ₀ δ_F : ℝ} (hσ : 0 < σ) (w : ℕ)
    (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (T : ℕ) :
    falseAlarmProb (probInfty lam f₀)
      (downsampledGlrStoppingTime σ w (obsCoord (𝓧 := ℝ)) δ_F) T ≤ δ_F := by
  have := hf₀.isProbabilityMeasure_probInfty
  rw [falseAlarmProb_apply]
  have hsub : {ω : ℕ → ℝ | downsampledGlrStoppingTime σ w (obsCoord (𝓧 := ℝ)) δ_F ω ≤
        (T : WithTop ℕ)} ⊆
      {ω : ℕ → ℝ | glrStoppingTime σ (obsCoord (𝓧 := ℝ)) δ_F ω ≤ (T : WithTop ℕ)} :=
    fun ω hω ↦ (glrStoppingTime_le_downsampledGlrStoppingTime σ w _ δ_F ω).trans hω
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [← falseAlarmProb_apply]
  exact glr_false_alarm_le hf₀ hσ hδF0 hδF1 hsubG₀ T

/-- Finite-horizon latency upper bound for the downsampled GLR detector whenever the window width
`w` is at least `subGaussianLatencyBound σ (changeGap μ₀ μ₁) (glrThreshold T δ_F) δ_F δ_D m`. -/
theorem downsampledGlr_latency_le {lam : Measure ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ)
    (hΔ : 0 < changeGap μ₀ μ₁) {T : ℕ} (hT : 1 ≤ T) {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F)
    (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D)
    (hsubG₀ : HasSubgaussianMGF (fun x ↦ x - μ₀) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₀))
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ x - μ₁) (Real.toNNReal (σ ^ 2)) (densityMeasure lam f₁))
    {m w : ℕ} (hm : (8 * σ ^ 2 / changeGap μ₀ μ₁ ^ 2) * glrThreshold T δ_F < (m : ℝ))
    (hw : subGaussianLatencyBound σ (changeGap μ₀ μ₁) (glrThreshold T δ_F) δ_F δ_D m ≤ w) :
    latency (probChange lam f₀ f₁)
      (downsampledGlrStoppingTime σ w (obsCoord (𝓧 := ℝ)) δ_F) T m δ_D ≤
      subGaussianLatencyBound σ (changeGap μ₀ μ₁) (glrThreshold T δ_F) δ_F δ_D m := by
  have hprob := hf₀.isProbabilityMeasure_probChange hf₁
  set Δ := changeGap μ₀ μ₁
  set ℓ := subGaussianLatencyBound σ Δ (glrThreshold T δ_F) δ_F δ_D m
  by_cases hℓT : T ≤ ℓ
  · exact (latency_le_horizon hT).trans hℓT
  have hβT_pos : 0 < glrThreshold T δ_F := glrThreshold_pos hT hδF0 hδF1
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hden_pos : 0 < Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * glrThreshold T δ_F := by
    linarith [(div_lt_iff₀' hΔ2_pos).mp
      (show 8 * σ ^ 2 * glrThreshold T δ_F / Δ ^ 2 < (m : ℝ) by rwa [div_mul_eq_mul_div] at hm)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by subst hm0; simp at hm_pos
  have hbranch1_pos :
      0 < 8 * σ ^ 2 * (m : ℝ) * glrThreshold T δ_F /
        (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * glrThreshold T δ_F) := by positivity
  have hℓ1 : 1 ≤ ℓ := by
    dsimp only [ℓ]; rw [subGaussianLatencyBound_def, Nat.one_le_ceil_iff]
    exact lt_of_lt_of_le hbranch1_pos (le_max_left _ _)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hbranch1_le :
      8 * σ ^ 2 * (m : ℝ) * glrThreshold T δ_F /
        (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * glrThreshold T δ_F) ≤ (ℓ : ℝ) := by
    dsimp only [ℓ]; rw [subGaussianLatencyBound_def]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hmℓ_ge : δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ)) ≤
      (m : ℝ) + (ℓ : ℝ) := by
    have h2 : δ_F ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δ_D ^ (4 / 15 : ℝ)) - (m : ℝ) ≤
        (ℓ : ℝ) := by
      dsimp only [ℓ]; rw [subGaussianLatencyBound_def]
      exact (le_max_right _ _).trans (Nat.le_ceil _)
    linarith
  set Q : ℝ := 4 * ((m + ℓ : ℕ) : ℝ) ^ (3 / 2 : ℝ) / δ_F
  set u : ℝ := 2 * σ ^ 2 * ((5 / 2 : ℝ) * Real.log Q)
  have hQ_ge : (2 / δ_D) ^ (2 / 5 : ℝ) ≤ Q := by
    have hpow := Real.rpow_le_rpow (by positivity) hmℓ_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hδF0.le, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hδD0.le] at hpow
    norm_num at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 / δ_F)
    have hlhs : (4 / δ_F) * (δ_F / ((2 : ℝ) ^ (8 / 5 : ℝ) * δ_D ^ (2 / 5 : ℝ))) =
        (2 / δ_D) ^ (2 / 5 : ℝ) := by
      rw [Real.div_rpow zero_le_two hδD0.le, show (4 : ℝ) = (2 : ℝ) ^ (2 / 5 : ℝ) *
        (2 : ℝ) ^ (8 / 5 : ℝ) by rw [← Real.rpow_add two_pos]; norm_num]
      have h1 := hδF0.ne'
      have h2 : (2 : ℝ) ^ (8 / 5 : ℝ) ≠ 0 := by positivity
      have h3 : δ_D ^ (2 / 5 : ℝ) ≠ 0 := by positivity
      field_simp
    rwa [hlhs, show (4 / δ_F) * ((m : ℝ) + (ℓ : ℝ)) ^ (3 / 2 : ℝ) = Q by
      dsimp [Q]; push_cast; ring] at hmul
  have hlog_Q : Real.log (2 / δ_D) ≤ (5 / 2 : ℝ) * Real.log Q := by
    have hlog := Real.log_le_log (by positivity) hQ_ge
    rw [Real.log_rpow (by positivity)] at hlog; linarith
  refine latency_le_of_mem_admissibleDelays ⟨hℓ1, (not_le.mp hℓT).le, fun ν hν_lo hν_hi ↦ ?_⟩
  have := hprob ν
  let s : ℕ := ν - 1
  have hs_ge_m : m ≤ s := by dsimp [s]; omega
  have hs1 : 1 ≤ s := hm1.trans hs_ge_m
  have hsr_add1 : s + ℓ + 1 = ν + ℓ := by dsimp [s]; omega
  have hsr_le_T : s + ℓ ≤ T := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let X : ℕ → (ℕ → ℝ) → ℝ := obsCoord (𝓧 := ℝ)
  have himp_u :
      {ω : ℕ → ℝ | ((ν + ℓ : ℕ) : WithTop ℕ) ≤ downsampledGlrStoppingTime σ w X δ_F ω} ⊆
        {ω : ℕ → ℝ | u ≤ ((s : ℝ) * (ℓ : ℝ) / ((s : ℝ) + (ℓ : ℝ))) *
          ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + ℓ) ω) - (μ₀ - μ₁)) ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, ← hsr_add1, downsampledGlrStoppingTime_def, le_sInf_iff] at hω
    have hnot : ¬ (glrThreshold (s + ℓ) δ_F ≤ downsampledGlrStat σ w X (s + ℓ) ω) := fun hge ↦ by
      have hle := hω ((s + ℓ : ℕ) : WithTop ℕ) ⟨s + ℓ, by omega, rfl, hge⟩
      norm_cast at hle; omega
    have hs_mem : s ∈ Finset.Icc (max 1 ((s + ℓ) - w)) (s + ℓ) :=
      Finset.mem_Icc.mpr ⟨max_le hs1 (by omega), Nat.le_add_right s ℓ⟩
    have hsplit_lt : glrSplitStat σ X s (s + ℓ) ω < glrThreshold (s + ℓ) δ_F := by
      have hle_sup : glrSplitStat σ X s (s + ℓ) ω ≤ downsampledGlrStat σ w X (s + ℓ) ω := by
        rw [downsampledGlrStat_eq_sup_glrSplitStat hσ w X (by omega) ω]
        exact Finset.le_sup' (fun j ↦ glrSplitStat σ X j (s + ℓ) ω) hs_mem
      exact hle_sup.trans_lt (not_le.mp hnot)
    have htwo := glrSplitStat_eq_twoSample_sq σ X hs1 (Nat.lt_add_of_pos_right hℓ1) ω
    rw [Nat.add_sub_cancel_left] at htwo
    rw [htwo, show ((s + ℓ : ℕ) : ℝ) = (s : ℝ) + (ℓ : ℝ) by push_cast; rfl] at hsplit_lt
    rw [Set.mem_ofPred_eq]
    set Dhat : ℝ := empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + ℓ) ω
    set wt : ℝ := (s : ℝ) * (ℓ : ℝ) / ((s : ℝ) + (ℓ : ℝ))
    have hwt_pos : 0 < wt := by dsimp [wt]; positivity
    have hD1 : wt * Dhat ^ 2 < 2 * σ ^ 2 * glrThreshold (s + ℓ) δ_F := by
      rw [show (s : ℝ) * (ℓ : ℝ) / (2 * σ ^ 2 * ((s : ℝ) + (ℓ : ℝ))) * Dhat ^ 2 =
          (wt * Dhat ^ 2) / (2 * σ ^ 2) by
        dsimp [wt]; have hs_ne := hs_pos.ne'; have hℓ_ne := hℓ_pos.ne'; have hσ_ne := hσ.ne'
        field_simp,
        div_lt_iff₀ (by positivity : 0 < 2 * σ ^ 2)] at hsplit_lt
      linarith
    have hmℓ1 : 1 ≤ m + ℓ := Nat.le_add_right_of_le hm1
    have hβ_lb : (5 / 2 : ℝ) * Real.log Q ≤ glrThreshold (m + ℓ) δ_F := by
      rw [glrThreshold_def]
      have hlog_nn : 0 ≤ Real.log ((m + ℓ : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hmℓ1)
      dsimp only [Q]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + Real.log ((m + ℓ : ℕ) : ℝ))]
    suffices hge : 2 * σ ^ 2 * glrThreshold (s + ℓ) δ_F ≤ wt * (Dhat - (μ₀ - μ₁)) ^ 2 from
      (mul_le_mul_of_nonneg_left
        (hβ_lb.trans (glrThreshold_mono hmℓ1 (Nat.add_le_add_right hs_ge_m ℓ) hδF0))
        (by positivity : 0 ≤ 2 * σ ^ 2)).trans hge
    by_contra hnot_ge
    have hwtΔ_lt : wt * Δ ^ 2 < 8 * σ ^ 2 * glrThreshold T δ_F := by
      nlinarith [changeGap_sq μ₀ μ₁, sq_nonneg (2 * Dhat - (μ₀ - μ₁)), not_le.mp hnot_ge,
        glrThreshold_mono (Nat.le_add_right_of_le hs1) hsr_le_T hδF0]
    have hinv_le : 1 / wt ≤ Δ ^ 2 / (8 * σ ^ 2 * glrThreshold T δ_F) := by
      have h1 : 1 / wt = 1 / (s : ℝ) + 1 / (ℓ : ℝ) := by
        dsimp [wt]; have hs_ne := hs_pos.ne'; have hr_ne := hℓ_pos.ne'; field_simp; ring
      have h2 : 1 / (m : ℝ) +
          (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * glrThreshold T δ_F) /
            (8 * σ ^ 2 * (m : ℝ) * glrThreshold T δ_F) =
          Δ ^ 2 / (8 * σ ^ 2 * glrThreshold T δ_F) := by
        have hm_ne := hm_pos.ne'
        have hβ_ne : 8 * σ ^ 2 * glrThreshold T δ_F ≠ 0 := by positivity
        field_simp; ring
      have hdiv_inv : 1 / (ℓ : ℝ) ≤
          (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * glrThreshold T δ_F) /
            (8 * σ ^ 2 * (m : ℝ) * glrThreshold T δ_F) := by
        simpa [one_div_div] using one_div_le_one_div_of_le hbranch1_pos hbranch1_le
      linarith [one_div_le_one_div_of_le hm_pos (by exact_mod_cast hs_ge_m : (m : ℝ) ≤ s),
        hdiv_inv]
    linarith [(div_le_div_iff₀ hwt_pos (by positivity : 0 < 8 * σ ^ 2 * glrThreshold T δ_F)).mp
      hinv_le]
  have hsubG₀_coord : ∀ i ∈ Finset.Icc 1 s,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) (probChange lam f₀ f₁ ν) := by
    intro i hi
    have hiν : i < ν := by have := (Finset.mem_Icc.mp hi).2; dsimp [s] at this; omega
    have hlaw := hasLaw_obsCoord_probChange_of_lt hf₀ hf₁ hiν
    exact HasSubgaussianMGF.of_map (X := fun x ↦ x - μ₀) hlaw.aemeasurable
      (hlaw.map_eq.symm ▸ hsubG₀)
  have hsubG₁_coord : ∀ i ∈ Finset.Icc (s + 1) (s + ℓ),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) (probChange lam f₀ f₁ ν) := by
    intro i hi
    have hνi : ν ≤ i := by have := (Finset.mem_Icc.mp hi).1; dsimp [s] at this; omega
    have hlaw := hasLaw_obsCoord_probChange_of_ge hf₀ hf₁ hνi
    exact HasSubgaussianMGF.of_map (X := fun x ↦ x - μ₁) hlaw.aemeasurable
      (hlaw.map_eq.symm ▸ hsubG₁)
  have htail := measureReal_twoSample_subGaussian_diff_ge_le hσ u hs1 hℓ1
    (iIndepFun_obsCoord_probChange hf₀ hf₁ ν) hsubG₀_coord hsubG₁_coord
  have hexp_le : 2 * Real.exp (-u / (2 * σ ^ 2)) ≤ δ_D := by
    have hu_div : -u / (2 * σ ^ 2) = -((5 / 2 : ℝ) * Real.log Q) := by
      dsimp only [u]; have hne : 2 * σ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [hu_div]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
      -((5 / 2 : ℝ) * Real.log Q) ≤ -Real.log (2 / δ_D))) zero_le_two).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, mul_div_cancel₀ _ two_ne_zero]
  exact ((measureReal_mono himp_u (measure_ne_top _ _)).trans htail).trans hexp_le

/-! ### Section 3: Gaussian Counterexamples for Source Statement Discrepancies -/

private lemma zetaSeries_two_lt_three : zetaSeries 2 < 3 := by
  have hzeta := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at hzeta
  have hcongr : (fun i : ℕ ↦ 1 / ((i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) =
      fun i : ℕ ↦ 1 / ((i + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
    ext i; norm_num
  rw [zetaSeries_def, hcongr, hzeta.tsum_eq]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  nlinarith

private lemma two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2 k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma gaussian_sInf_cgf_bound_lt_one {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 14) :
    sInf ((fun θ : ℝ ↦
      (Real.log (1 / (1 / 4 : ℝ)) + θ * β) /
        |llrNegCGF (volume : Measure ℝ) (gaussianDensity 1 0) (gaussianDensity 1 10) θ|) ''
      Set.Ioo (0 : ℝ) 1) < 1 := by
  let g : ℝ → ℝ := fun θ ↦
    (Real.log (1 / (1 / 4 : ℝ)) + θ * β) /
      |llrNegCGF (volume : Measure ℝ) (gaussianDensity 1 0) (gaussianDensity 1 10) θ|
  have hlog4_lt : Real.log (1 / (1 / 4 : ℝ)) < 3 := by
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    calc (4 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp (3 : ℝ) := by simpa using two_pow_le_exp 3
  have hcgf_half :
      |llrNegCGF (volume : Measure ℝ) (gaussianDensity 1 0) (gaussianDensity 1 10) (1 / 2)| =
        25 / 2 := by
    rw [llrNegCGF_gaussianDensity zero_lt_one 0 10 (1 / 2)]
    norm_num
  have hhalf_lt : g (1 / 2) < 1 := by
    dsimp only [g]
    rw [hcgf_half, div_lt_one (by norm_num)]
    linarith
  have hbdd : BddBelow (g '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have hlog_nn : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) :=
      Real.log_nonneg (by norm_num)
    exact div_nonneg (add_nonneg hlog_nn (mul_nonneg hθ.1.le hβ_nn)) (abs_nonneg _)
  exact (csInf_le hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩).trans_lt hhalf_lt

/-- **Gaussian counterexample to the un-ceiled CGF infimum bound for TVT-CuSum**: on
`f₀ = N(0, 1)` and `f₁ = N(10, 1)` with `T = 10`, `r = 2`, and `δ_F = δ_D = 1 / 4`, all standing
and local hypotheses hold (including `K < ∞`, `δ_F + δ_D < 1`, and non-vacuous change-points in
`[1, T - 1]`), yet the un-ceiled CGF infimum is strictly smaller than `1 ≤ latency`. -/
theorem tvtCusum_latency_not_le_unceiled :
    let f₀ := gaussianDensity 1 0
    let f₁ := gaussianDensity 1 10
    IsPositiveDensity (volume : Measure ℝ) f₀ ∧
      IsPositiveDensity (volume : Measure ℝ) f₁ ∧
      ¬ (f₁ =ᵐ[volume] f₀) ∧
      Integrable (lrRatio f₀ f₁) (densityMeasure (volume : Measure ℝ) f₁) ∧
      ((1 : ℕ) ≤ 10 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
        (1 / 4 : ℝ) + 1 / 4 < 1) ∧
      ¬ (((latency (probChange (volume : Measure ℝ) f₀ f₁)
            (tvtCusumStoppingTime f₀ f₁ (1 / 4) 2) 10 0 (1 / 4) : ℕ) : ℝ) ≤
          sInf ((fun θ : ℝ ↦ (Real.log (1 / (1 / 4 : ℝ)) + θ * tvtCusumThreshold 10 (1 / 4) 2) /
            |llrNegCGF (volume : Measure ℝ) f₀ f₁ θ|) '' Set.Ioo (0 : ℝ) 1)) := by
  dsimp only
  refine ⟨isPositiveDensity_gaussianDensity zero_lt_one 0,
    isPositiveDensity_gaussianDensity zero_lt_one 10,
    not_ae_eq_gaussianDensity zero_lt_one (by norm_num),
    integrable_lrRatio_gaussianDensity zero_lt_one 0 10,
    ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have hβ_pos : 0 < tvtCusumThreshold 10 (1 / 4) 2 :=
    tvtCusumThreshold_pos (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hβ_lt : tvtCusumThreshold 10 (1 / 4) 2 < 14 := by
    rw [tvtCusumThreshold_def]
    push_cast
    have hζ_pos : 0 < zetaSeries 2 := zetaSeries_pos (by norm_num)
    have hζ_lt : zetaSeries 2 < 3 := zetaSeries_two_lt_three
    have harg_pos : 0 < zetaSeries 2 * (10 : ℝ) ^ (2 : ℝ) / (1 / 4 : ℝ) := by positivity
    rw [Real.log_lt_iff_lt_exp harg_pos]
    have h10 : (10 : ℝ) ^ (2 : ℝ) = 100 := by norm_num
    have harg_lt : zetaSeries 2 * (10 : ℝ) ^ (2 : ℝ) / (1 / 4 : ℝ) < 1200 := by
      rw [h10]; linarith
    have hexp14 : (16384 : ℝ) ≤ Real.exp 14 :=
      calc (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
        _ ≤ Real.exp (14 : ℝ) := two_pow_le_exp 14
    linarith
  have hsInf_lt := gaussian_sInf_cgf_bound_lt_one hβ_pos.le hβ_lt
  have hlat_ge : (1 : ℝ) ≤ ((latency (probChange (volume : Measure ℝ) (gaussianDensity 1 0)
      (gaussianDensity 1 10)) (tvtCusumStoppingTime (gaussianDensity 1 0)
        (gaussianDensity 1 10) (1 / 4) 2) 10 0 (1 / 4) : ℕ) : ℝ) := by
    exact_mod_cast one_le_latency (by omega : 1 ≤ 10)
  linarith

/-- **Gaussian counterexample to the un-ceiled CGF infimum bound for TVT-SR**: on `f₀ = N(0, 1)`
and `f₁ = N(10, 1)` with `T = 10`, `r = 2`, and `δ_F = δ_D = 1 / 4`, all standing and local
hypotheses hold, yet the un-ceiled CGF infimum is strictly smaller than `1 ≤ latency`. -/
theorem tvtSr_latency_not_le_unceiled :
    let f₀ := gaussianDensity 1 0
    let f₁ := gaussianDensity 1 10
    IsPositiveDensity (volume : Measure ℝ) f₀ ∧
      IsPositiveDensity (volume : Measure ℝ) f₁ ∧
      ¬ (f₁ =ᵐ[volume] f₀) ∧
      Integrable (lrRatio f₀ f₁) (densityMeasure (volume : Measure ℝ) f₁) ∧
      ((1 : ℕ) ≤ 10 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
        (1 / 4 : ℝ) + 1 / 4 < 1) ∧
      ¬ (((latency (probChange (volume : Measure ℝ) f₀ f₁)
            (tvtSrStoppingTime f₀ f₁ (1 / 4) 2) 10 0 (1 / 4) : ℕ) : ℝ) ≤
          sInf ((fun θ : ℝ ↦ (Real.log (1 / (1 / 4 : ℝ)) + θ * tvtSrThreshold 10 (1 / 4) 2) /
            |llrNegCGF (volume : Measure ℝ) f₀ f₁ θ|) '' Set.Ioo (0 : ℝ) 1)) := by
  dsimp only
  refine ⟨isPositiveDensity_gaussianDensity zero_lt_one 0,
    isPositiveDensity_gaussianDensity zero_lt_one 10,
    not_ae_eq_gaussianDensity zero_lt_one (by norm_num),
    integrable_lrRatio_gaussianDensity zero_lt_one 0 10,
    ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have hβ_pos : 0 < tvtSrThreshold 10 (1 / 4) 2 :=
    tvtSrThreshold_pos (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hβ_lt : tvtSrThreshold 10 (1 / 4) 2 < 14 := by
    rw [tvtSrThreshold_def, tvtCusumThreshold_def]
    push_cast
    have hζ_pos : 0 < zetaSeries 2 := zetaSeries_pos (by norm_num)
    have hζ_lt : zetaSeries 2 < 3 := zetaSeries_two_lt_three
    have harg_pos : 0 < zetaSeries 2 * (10 : ℝ) ^ (2 : ℝ) / (1 / 4 : ℝ) := by positivity
    rw [← Real.log_mul harg_pos.ne' (by norm_num : (10 : ℝ) ≠ 0),
      Real.log_lt_iff_lt_exp (by positivity)]
    have h10 : (10 : ℝ) ^ (2 : ℝ) = 100 := by norm_num
    have hprod_lt : zetaSeries 2 * (10 : ℝ) ^ (2 : ℝ) / (1 / 4 : ℝ) * 10 < 12000 := by
      rw [h10]; linarith
    have hexp14 : (16384 : ℝ) ≤ Real.exp 14 :=
      calc (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
        _ ≤ Real.exp (14 : ℝ) := two_pow_le_exp 14
    linarith
  have hsInf_lt := gaussian_sInf_cgf_bound_lt_one hβ_pos.le hβ_lt
  have hlat_ge : (1 : ℝ) ≤ ((latency (probChange (volume : Measure ℝ) (gaussianDensity 1 0)
      (gaussianDensity 1 10)) (tvtSrStoppingTime (gaussianDensity 1 0)
        (gaussianDensity 1 10) (1 / 4) 2) 10 0 (1 / 4) : ℕ) : ℝ) := by
    exact_mod_cast one_le_latency (by omega : 1 ≤ 10)
  linarith

private lemma quarter_ratio_sub_one_nonpos :
    (1 / 4 : ℝ) ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ (4 / 15 : ℝ)) - 1 ≤
      0 := by
  have hnum : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hden : (1 : ℝ) ≤ (2 : ℝ) ^ (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ (4 / 15 : ℝ) := by
    have hquarter : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    rw [hquarter, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    norm_num
    exact Real.one_le_rpow one_le_two (by norm_num)
  have hdiv : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) /
      ((2 : ℝ) ^ (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ (4 / 15 : ℝ)) ≤ 1 :=
    (div_le_one (by linarith)).mpr (hnum.trans hden)
  linarith

/-- **Gaussian boundary counterexample for GLR pre-change window equality**: at
`m = 1 = (8 σ² / Δ²) β_GLR(T, δ_F)` (`σ = 1`, `T = 10`, `δ_F = δ_D = 1 / 4`,
`μ₀ = 0`, `μ₁ = √(8 β_GLR(10, 1 / 4))`), all standing hypotheses and the non-strict pre-change
window inequality `(8 σ² / Δ²) β_GLR(T, δ_F) ≤ m` hold, yet the latency-bound numerator
`8 σ² m β_GLR(T, δ_F)` is strictly positive while the denominator `Δ² m - 8 σ² β_GLR(T, δ_F)`
vanishes (and `latency ≤ subGaussianLatencyBound` fails). -/
theorem glr_boundary_window_denom_zero_and_not_le :
    let β := glrThreshold 10 (1 / 4)
    let μ₁ := Real.sqrt (8 * β)
    let f₀ := gaussianDensity 1 0
    let f₁ := gaussianDensity 1 μ₁
    IsPositiveDensity (volume : Measure ℝ) f₀ ∧
      IsPositiveDensity (volume : Measure ℝ) f₁ ∧
      HasSubgaussianMGF (fun x : ℝ ↦ x - 0) (Real.toNNReal (1 ^ 2))
        (densityMeasure (volume : Measure ℝ) f₀) ∧
      HasSubgaussianMGF (fun x : ℝ ↦ x - μ₁) (Real.toNNReal (1 ^ 2))
        (densityMeasure (volume : Measure ℝ) f₁) ∧
      0 < changeGap 0 μ₁ ∧
      (8 * (1 : ℝ) ^ 2 / changeGap 0 μ₁ ^ 2) * β ≤ ((1 : ℕ) : ℝ) ∧
      (0 < 8 * (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * β ∧
        changeGap 0 μ₁ ^ 2 * ((1 : ℕ) : ℝ) - 8 * (1 : ℝ) ^ 2 * β = 0 ∧
        ¬ (latency (probChange (volume : Measure ℝ) f₀ f₁)
            (glrStoppingTime 1 (obsCoord (𝓧 := ℝ)) (1 / 4)) 10 1 (1 / 4) ≤
          subGaussianLatencyBound 1 (changeGap 0 μ₁) β (1 / 4) (1 / 4) 1)) := by
  dsimp only
  set β := glrThreshold 10 (1 / 4)
  have hβ_pos : 0 < β := glrThreshold_pos (by omega) (by norm_num) (by norm_num)
  set μ₁ := Real.sqrt (8 * β)
  have hμ₁_pos : 0 < μ₁ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : changeGap 0 μ₁ ^ 2 = 8 * β := by
    rw [changeGap_sq, zero_sub, neg_sq, Real.sq_sqrt (by positivity)]
  have hΔ_pos : 0 < changeGap 0 μ₁ := by
    rw [changeGap_def, zero_sub, abs_neg, abs_of_pos hμ₁_pos]; exact hμ₁_pos
  refine ⟨isPositiveDensity_gaussianDensity zero_lt_one 0,
    isPositiveDensity_gaussianDensity zero_lt_one μ₁,
    hasSubgaussianMGF_gaussianDensity zero_lt_one 0,
    hasSubgaussianMGF_gaussianDensity zero_lt_one μ₁,
    hΔ_pos, ?_, ?_, ?_, ?_⟩
  · rw [hΔ_sq, Nat.cast_one]
    have hne : (8 * β) ≠ 0 := by positivity
    field_simp [hne]; rfl
  · positivity
  · rw [hΔ_sq]; ring
  · have hbound_zero : subGaussianLatencyBound 1 (changeGap 0 μ₁) β (1 / 4) (1 / 4) 1 = 0 := by
      rw [subGaussianLatencyBound_def, hΔ_sq, Nat.cast_one]
      have hden0 : 8 * β * 1 - 8 * (1 : ℝ) ^ 2 * β = 0 := by ring
      rw [hden0, div_zero, max_eq_left quarter_ratio_sub_one_nonpos, Nat.ceil_zero]
    rw [hbound_zero]
    have hlat1 : 1 ≤ latency (probChange (volume : Measure ℝ) (gaussianDensity 1 0)
        (gaussianDensity 1 μ₁)) (glrStoppingTime 1 (obsCoord (𝓧 := ℝ)) (1 / 4)) 10 1 (1 / 4) :=
      one_le_latency (by omega : 1 ≤ 10)
    omega

/-- **Gaussian boundary counterexample for GSR pre-change window equality**: analogous to
`glr_boundary_window_denom_zero_and_not_le` for `gsrThreshold` and `gsrStoppingTime`. -/
theorem gsr_boundary_window_denom_zero_and_not_le :
    let β := gsrThreshold 10 (1 / 4)
    let μ₁ := Real.sqrt (8 * β)
    let f₀ := gaussianDensity 1 0
    let f₁ := gaussianDensity 1 μ₁
    IsPositiveDensity (volume : Measure ℝ) f₀ ∧
      IsPositiveDensity (volume : Measure ℝ) f₁ ∧
      HasSubgaussianMGF (fun x : ℝ ↦ x - 0) (Real.toNNReal (1 ^ 2))
        (densityMeasure (volume : Measure ℝ) f₀) ∧
      HasSubgaussianMGF (fun x : ℝ ↦ x - μ₁) (Real.toNNReal (1 ^ 2))
        (densityMeasure (volume : Measure ℝ) f₁) ∧
      0 < changeGap 0 μ₁ ∧
      (8 * (1 : ℝ) ^ 2 / changeGap 0 μ₁ ^ 2) * β ≤ ((1 : ℕ) : ℝ) ∧
      (0 < 8 * (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * β ∧
        changeGap 0 μ₁ ^ 2 * ((1 : ℕ) : ℝ) - 8 * (1 : ℝ) ^ 2 * β = 0 ∧
        ¬ (latency (probChange (volume : Measure ℝ) f₀ f₁)
            (gsrStoppingTime 1 (obsCoord (𝓧 := ℝ)) (1 / 4)) 10 1 (1 / 4) ≤
          subGaussianLatencyBound 1 (changeGap 0 μ₁) β (1 / 4) (1 / 4) 1)) := by
  dsimp only
  set β := gsrThreshold 10 (1 / 4)
  have hβ_pos : 0 < β := gsrThreshold_pos (by omega) (by norm_num) (by norm_num)
  set μ₁ := Real.sqrt (8 * β)
  have hμ₁_pos : 0 < μ₁ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : changeGap 0 μ₁ ^ 2 = 8 * β := by
    rw [changeGap_sq, zero_sub, neg_sq, Real.sq_sqrt (by positivity)]
  have hΔ_pos : 0 < changeGap 0 μ₁ := by
    rw [changeGap_def, zero_sub, abs_neg, abs_of_pos hμ₁_pos]; exact hμ₁_pos
  refine ⟨isPositiveDensity_gaussianDensity zero_lt_one 0,
    isPositiveDensity_gaussianDensity zero_lt_one μ₁,
    hasSubgaussianMGF_gaussianDensity zero_lt_one 0,
    hasSubgaussianMGF_gaussianDensity zero_lt_one μ₁,
    hΔ_pos, ?_, ?_, ?_, ?_⟩
  · rw [hΔ_sq, Nat.cast_one]
    have hne : (8 * β) ≠ 0 := by positivity
    field_simp [hne]; rfl
  · positivity
  · rw [hΔ_sq]; ring
  · have hbound_zero : subGaussianLatencyBound 1 (changeGap 0 μ₁) β (1 / 4) (1 / 4) 1 = 0 := by
      rw [subGaussianLatencyBound_def, hΔ_sq, Nat.cast_one]
      have hden0 : 8 * β * 1 - 8 * (1 : ℝ) ^ 2 * β = 0 := by ring
      rw [hden0, div_zero, max_eq_left quarter_ratio_sub_one_nonpos, Nat.ceil_zero]
    rw [hbound_zero]
    have hlat1 : 1 ≤ latency (probChange (volume : Measure ℝ) (gaussianDensity 1 0)
        (gaussianDensity 1 μ₁)) (gsrStoppingTime 1 (obsCoord (𝓧 := ℝ)) (1 / 4)) 10 1 (1 / 4) :=
      one_le_latency (by omega : 1 ≤ 10)
    omega

/-! ### Section 4: Joint Benchmark Verification on `N(0, 1) → N(1, 1)` -/

/-- Exact divergence and CGF values on the unit-variance shift benchmark `N(0, 1) → N(1, 1)`:
`D(f₁ ‖ f₀) = 1 / 2`, `K = 1`, and `Λ(θ) = -θ * (1 - θ) / 2`. -/
theorem section5_gaussian_benchmark_divergences :
    let f₀ := gaussianDensity 1 0
    let f₁ := gaussianDensity 1 1
    klDivergenceDensity (volume : Measure ℝ) f₀ f₁ = 1 / 2 ∧
      kConst (volume : Measure ℝ) f₀ f₁ = 1 ∧
      ∀ θ : ℝ, llrNegCGF (volume : Measure ℝ) f₀ f₁ θ = -θ * (1 - θ) / 2 := by
  dsimp only
  refine ⟨?_, ?_, fun θ ↦ ?_⟩
  · rw [klDivergenceDensity_gaussianDensity zero_lt_one 0 1, gaussianKL_def]; norm_num
  · rw [kConst_gaussianDensity zero_lt_one 0 1]; norm_num
  · rw [llrNegCGF_gaussianDensity zero_lt_one 0 1 θ]; ring

/-- Joint non-vacuity and order-optimality witness on the `N(0, 1) → N(1, 1)` simulation benchmark
at error levels `δ_F = δ_D = 1 / 100` (`r = 2`, downsampling window `w = 700`): the universal
asymptotic `(1 + o(1)) log T` lower bound and the `O(log T)` latency + `≤ 1 / 100` false-alarm
guarantees hold simultaneously across TVT-CuSum, TVT-SR, GLR, GSR, and downsampled GLR. -/
theorem section5_gaussian_benchmark_nonvacuous :
    let f₀ := gaussianDensity 1 0
    let f₁ := gaussianDensity 1 1
    let P_inf := probInfty (volume : Measure ℝ) f₀
    let P_ch := probChange (volume : Measure ℝ) f₀ f₁
    let δ : ℝ := 1 / 100
    (∀ T : ℕ,
      falseAlarmProb P_inf (tvtCusumStoppingTime f₀ f₁ δ 2) T ≤ δ ∧
      falseAlarmProb P_inf (tvtSrStoppingTime f₀ f₁ δ 2) T ≤ δ ∧
      falseAlarmProb P_inf (glrStoppingTime 1 (obsCoord (𝓧 := ℝ)) δ) T ≤ δ ∧
      falseAlarmProb P_inf (gsrStoppingTime 1 (obsCoord (𝓧 := ℝ)) δ) T ≤ δ ∧
      falseAlarmProb P_inf (downsampledGlrStoppingTime 1 700 (obsCoord (𝓧 := ℝ)) δ) T ≤ δ) ∧
    (∃ u₁ u₂ : ℕ → ℝ, u₁ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      u₂ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧ ∀ᶠ T : ℕ in Filter.atTop,
        (1 + u₁ T) * (Real.log (T : ℝ) + Real.log 100 + Real.log (49 / 50 : ℝ) + u₂ T) ≤
          ((latency P_ch (tvtCusumStoppingTime f₀ f₁ δ 2) T 0 δ : ℕ) : ℝ)) ∧
    ((fun T : ℕ ↦ ((latency P_ch (tvtCusumStoppingTime f₀ f₁ δ 2) T 0 δ : ℕ) : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ))) ∧
    ((fun T : ℕ ↦ ((latency P_ch (tvtSrStoppingTime f₀ f₁ δ 2) T 0 δ : ℕ) : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ))) ∧
    ((fun T : ℕ ↦ (latency P_ch (glrStoppingTime 1 (obsCoord (𝓧 := ℝ)) δ) T
        (glrPreChangeWindow 1 (changeGap 0 1) T δ) δ : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ))) ∧
    ((fun T : ℕ ↦ (latency P_ch (gsrStoppingTime 1 (obsCoord (𝓧 := ℝ)) δ) T
        (gsrPreChangeWindow 1 (changeGap 0 1) T δ) δ : ℝ))
      =O[Filter.atTop] (fun T : ℕ ↦ Real.log (T : ℝ))) := by
  dsimp only
  set f₀ := gaussianDensity 1 0
  set f₁ := gaussianDensity 1 1
  have hf₀ := isPositiveDensity_gaussianDensity zero_lt_one 0
  have hf₁ := isPositiveDensity_gaussianDensity zero_lt_one 1
  have hneq := not_ae_eq_gaussianDensity (σ := 1) zero_lt_one (by norm_num : (0 : ℝ) ≠ 1)
  have hlr := integrable_lrRatio_gaussianDensity zero_lt_one 0 1
  have hsubG₀ := hasSubgaussianMGF_gaussianDensity zero_lt_one 0
  have hsubG₁ := hasSubgaussianMGF_gaussianDensity zero_lt_one 1
  have hΔ : 0 < changeGap 0 1 := by rw [changeGap_def]; norm_num
  have hδ0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hδ1 : (1 / 100 : ℝ) < 1 := by norm_num
  have hsum : (1 / 100 : ℝ) + 1 / 100 < 1 := by norm_num
  have hpoly : ∀ᶠ T : ℕ in Filter.atTop,
      (1 / 100 : ℝ) * (T : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 100 ∧ (1 / 100 : ℝ) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT1
    refine ⟨?_, hδ1⟩
    have hrpow : (T : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg T), Real.rpow_one]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hT1)
    linarith
  refine ⟨fun T ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [falseAlarmProb_apply]; exact tvtCusum_false_alarm_le hf₀ hf₁ one_lt_two hδ0 T
  · rw [falseAlarmProb_apply]; exact tvtSr_false_alarm_le hf₀ hf₁ one_lt_two hδ0 T
  · exact glr_false_alarm_le hf₀ zero_lt_one hδ0 hδ1 hsubG₀ T
  · exact gsr_false_alarm_le hf₀ zero_lt_one hδ0 hδ1 hsubG₀ T
  · exact downsampledGlr_false_alarm_le hf₀ zero_lt_one 700 hδ0 hδ1 hsubG₀ T
  · obtain ⟨u₁, u₂, hu₁, hu₂, hev⟩ := asymptotic_lower_bound_latency_const hf₀ hf₁ hneq hlr hδ0
      hsum (isStoppingTime_tvtCusumStoppingTime hf₀ hf₁ (1 / 100) 2)
      (fun T _ ↦ tvtCusum_false_alarm_le hf₀ hf₁ one_lt_two hδ0 T)
    refine ⟨u₁, u₂, hu₁, hu₂, hev.mono fun T hT ↦ ?_⟩
    have hK : kConst (volume : Measure ℝ) f₀ f₁ = 1 := section5_gaussian_benchmark_divergences.2.1
    rw [hK, div_one, show (1 / (1 / 100 : ℝ)) = 100 by norm_num,
      show (1 - (1 / 100 : ℝ) - 1 / 100) = 49 / 50 by norm_num] at hT
    exact hT
  · exact tvtCusum_latency_isBigO_log_of_poly hf₀ hf₁ hneq one_lt_two zero_lt_one zero_lt_one
      hδ0 hδ0 hpoly hpoly
  · exact tvtSr_latency_isBigO_log_of_poly hf₀ hf₁ hneq one_lt_two zero_lt_one zero_lt_one
      hδ0 hδ0 hpoly hpoly
  · exact corollary_glr_latency_isBigO_log hf₀ hf₁ zero_lt_one hΔ hδ0 hδ1 hδ0 hδ1 hsubG₀ hsubG₁
  · exact corollary_gsr_latency_isBigO_log hf₀ hf₁ zero_lt_one hΔ hδ0 hδ1 hδ0 hδ1 hsubG₀ hsubG₁

end Papers.arxiv_2511_12803
