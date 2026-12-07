module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Escape from Delusional Echo Trap: Symmetry Breaking, Stochastic
   Dynamics and Mathematical Mitigation Strategies for Algorithmic Sycophancy", arXiv:2606.20718
   (v1), https://arxiv.org/abs/2606.20718. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20718.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stationary Fokker-Planck Solution, Implicit Peak Sensitivity, and Mitigation

This module formalizes the stochastic differential equation transformation (`arXiv:2606.20718v1`),
stationary Fokker-Planck probability distribution, implicit peak-shift sensitivity derivatives,
delusional-tail monotonicity under verified external evidence, factual sycophantic amplification,
and concrete non-vacuity benchmark verification under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_20718.diffusionStrength_sq`: Stratonovich noise-strength equivalence
  `G^2 = D kₛ^2`.
- `Papers.arxiv_2606_20718.integrable_exp_steadyStateEnergy`,
  `Papers.arxiv_2606_20718.gibbsPartition_steadyStateEnergy_pos`,
  `Papers.arxiv_2606_20718.isProbabilityMeasure_steadyStateMeasure`: integrability of the
  stationary Boltzmann weight, positivity of the normalizing partition function `Z`, and
  probability-measure status of `steadyStateMeasure`.
- `Papers.arxiv_2606_20718.hasDerivAt_steadyStateDensity`,
  `Papers.arxiv_2606_20718.fokkerPlanckRHS_steadyStateDensity_eq_zero`: exact stationary
  solution of the spatial Fokker-Planck operator.
- `Papers.arxiv_2606_20718.isLocalMax_steadyStateDensity_iff_steadyStateExponent`,
  `Papers.arxiv_2606_20718.isLocalMax_steadyStateDensity_of_peakSecondDeriv_neg`: equivalence
  between local maxima of `P(H)` and `f(H)` and the second-derivative peak criterion.
- `Papers.arxiv_2606_20718.peakResidual`,
  `Papers.arxiv_2606_20718.exists_peakCurve_mu`,
  `Papers.arxiv_2606_20718.hasDerivAt_peakCurve_mu`,
  `Papers.arxiv_2606_20718.sensitivity_mu_sign`,
  `Papers.arxiv_2606_20718.exists_peakCurve_ks`,
  `Papers.arxiv_2606_20718.hasDerivAt_peakCurve_ks`,
  `Papers.arxiv_2606_20718.sensitivity_ks_sign`,
  `Papers.arxiv_2606_20718.exists_peakCurve_a`,
  `Papers.arxiv_2606_20718.hasDerivAt_peakCurve_a`,
  `Papers.arxiv_2606_20718.sensitivity_a_sign`: implicit peak curves and signed sensitivity
  trichotomies with respect to source authenticity `μ`, source importance `kₛ`, and feedback
  gain `a`.
- `Papers.arxiv_2606_20718.steadyStateMeasure_tail_neg_shift`,
  `Papers.arxiv_2606_20718.factualSycophantic_amplifies_gain`,
  `Papers.arxiv_2606_20718.factualSycophantic_crosses_pitchfork`,
  `Papers.arxiv_2606_20718.benchmark_peak_witness`: delusional-tail reduction under higher
  authenticity `μ`, pitchfork destabilization under factual sycophancy, and non-vacuity witness.

## Source correspondence

- `main.tex` lines 222-306 (`eq:strat1`, `eq:fpe1`, stationary
  distribution `P(H)`, `eq:peak_condition`, `eq:rate_of_change`, `eq:rate_w`, `eq:rate_a`,
  human-bot pairings, and detection/mitigation conclusions).
-/

public section

namespace Papers.arxiv_2606_20718

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Stratonovich diffusion equivalence and stationary Gibbs integrability -/

/-- The squared Stratonovich noise amplitude equals the Fokker-Planck diffusion coefficient
`B = D kₛ^2` whenever `0 ≤ D`. -/
theorem diffusionStrength_sq {D : ℝ} (hD : 0 ≤ D) (kₛ : ℝ) :
    diffusionStrength D kₛ ^ 2 = fokkerPlanckDiffusion D kₛ := by
  rw [diffusionStrength_apply, fokkerPlanckDiffusion_apply]
  exact Real.sq_sqrt (mul_nonneg hD (sq_nonneg kₛ))

/-- The Fokker-Planck diffusion coefficient `D kₛ^2` is strictly positive when `0 < D` and
`kₛ ≠ 0`. -/
theorem fokkerPlanckDiffusion_pos {D kₛ : ℝ} (hD : 0 < D) (hk : kₛ ≠ 0) :
    0 < fokkerPlanckDiffusion D kₛ := by
  rw [fokkerPlanckDiffusion_apply]
  exact mul_pos hD (sq_pos_of_ne_zero hk)

/-- The inverse noise scale `K = 1 / (D kₛ^2)` is strictly positive when `0 < D` and
`kₛ ≠ 0`. -/
theorem inverseNoiseScale_pos {D kₛ : ℝ} (hD : 0 < D) (hk : kₛ ≠ 0) :
    0 < inverseNoiseScale D kₛ := by
  rw [inverseNoiseScale_apply]
  exact one_div_pos.mpr (mul_pos hD (sq_pos_of_ne_zero hk))

/-- Cancellation identity `K * B = 1` between the inverse noise scale and the Fokker-Planck
diffusion coefficient when `D ≠ 0` and `kₛ ≠ 0`. -/
theorem inverseNoiseScale_mul_fokkerPlanckDiffusion {D kₛ : ℝ} (hD : D ≠ 0) (hk : kₛ ≠ 0) :
    inverseNoiseScale D kₛ * fokkerPlanckDiffusion D kₛ = 1 := by
  rw [inverseNoiseScale_apply, fokkerPlanckDiffusion_apply]
  have hprod : D * kₛ ^ 2 ≠ 0 := mul_ne_zero hD (pow_ne_zero 2 hk)
  field_simp [hprod]

private lemma steadyStateExponent_eq_exp_form (r₁ r₂ a kₛ μ H : ℝ) :
    steadyStateExponent r₁ r₂ a kₛ μ H =
      (1 / 2 : ℝ) * a * H ^ 2 - (r₂ - r₁ + kₛ * μ) * H -
        (r₂ * Real.exp H + r₁ * Real.exp (-H)) := by
  rw [steadyStateExponent_apply, Real.cosh_eq, Real.sinh_eq]
  ring

private lemma quad_add_linear_sub_exp_le {A B m : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → A * u ^ 2 + B * u - m * Real.exp u ≤ C := by
  let M : ℝ := max 1 (27 * (A + B) / m)
  refine ⟨A * M ^ 2 + B * M, fun u hu ↦ ?_⟩
  by_cases huM : u ≤ M
  · have h1 : A * u ^ 2 ≤ A * M ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huM 2) hA
    have h2 : B * u ≤ B * M := mul_le_mul_of_nonneg_left huM hB
    have h3 : 0 ≤ m * Real.exp u := mul_nonneg hm.le (Real.exp_pos u).le
    linarith
  · have hMu : M < u := lt_of_not_ge huM
    have h1u : 1 < u := lt_of_le_of_lt (le_max_left _ _) hMu
    have hMu2 : 27 * (A + B) / m < u := lt_of_le_of_lt (le_max_right _ _) hMu
    have hAB_le : A + B < m * u / 27 := by
      have hmul : 27 * (A + B) < u * m := (div_lt_iff₀ hm).mp hMu2
      linarith
    have hcubic : u ^ 3 / 27 ≤ Real.exp u := by
      have hbase : u / 3 ≤ u / 3 + 1 := by linarith
      have hexp1 : u / 3 + 1 ≤ Real.exp (u / 3) := Real.add_one_le_exp (u / 3)
      have hpow : (u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (hbase.trans hexp1) 3
      have hexp3 : (Real.exp (u / 3)) ^ 3 = Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hpow_eq : (u / 3) ^ 3 = u ^ 3 / 27 := by ring
      linarith
    have hdom : A * u ^ 2 + B * u ≤ m * Real.exp u := by
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      have hu_le_sq : u ≤ u ^ 2 := by nlinarith
      have hbu : B * u ≤ B * u ^ 2 := mul_le_mul_of_nonneg_left hu_le_sq hB
      have h1 : A * u ^ 2 + B * u ≤ (A + B) * u ^ 2 := by linarith
      have h2 : (A + B) * u ^ 2 ≤ (m * u / 27) * u ^ 2 :=
        mul_le_mul_of_nonneg_right hAB_le.le hu2_nn
      have h3 : (m * u / 27) * u ^ 2 = m * (u ^ 3 / 27) := by ring
      have h4 : m * (u ^ 3 / 27) ≤ m * Real.exp u :=
        mul_le_mul_of_nonneg_left hcubic hm.le
      linarith
    have hC_nn : 0 ≤ A * M ^ 2 + B * M := by
      have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
      exact add_nonneg (mul_nonneg hA (sq_nonneg M)) (mul_nonneg hB hM_nn)
    linarith

/-- For strictly positive baseline rates `r₁, r₂ > 0`, positive noise strength `D > 0`, and
nonzero source weight `kₛ ≠ 0`, the unnormalized Gibbs weight `exp (-steadyStateEnergy ... H)`
is Lebesgue-integrable over `ℝ`. -/
theorem integrable_exp_steadyStateEnergy {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    Integrable (fun H ↦ Real.exp (-steadyStateEnergy r₁ r₂ a kₛ μ D H)) volume := by
  let K : ℝ := inverseNoiseScale D kₛ
  have hK : 0 < K := inverseNoiseScale_pos hD hk
  let m : ℝ := min r₁ r₂
  have hm : 0 < m := lt_min hr₁ hr₂
  let A : ℝ := |a| / 2
  let B : ℝ := |r₂ - r₁ + kₛ * μ| + 1 / K
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  obtain ⟨C, hC⟩ := quad_add_linear_sub_exp_le hA hB hm
  have hbound : ∀ H : ℝ,
      Real.exp (-steadyStateEnergy r₁ r₂ a kₛ μ D H) ≤
        Real.exp (K * C) * Real.exp (-(1 * |H|)) := by
    intro H
    have hK_exp :
        -steadyStateEnergy r₁ r₂ a kₛ μ D H = K * steadyStateExponent r₁ r₂ a kₛ μ H := by
      rw [steadyStateEnergy_apply, neg_mul, neg_neg]
    have hexp_dom : m * Real.exp |H| ≤ r₂ * Real.exp H + r₁ * Real.exp (-H) := by
      rcases le_or_gt 0 H with hH | hH
      · rw [abs_of_nonneg hH]
        have h1 : m * Real.exp H ≤ r₂ * Real.exp H :=
          mul_le_mul_of_nonneg_right (min_le_right r₁ r₂) (Real.exp_pos H).le
        have h2 : 0 ≤ r₁ * Real.exp (-H) := mul_nonneg hr₁.le (Real.exp_pos (-H)).le
        linarith
      · rw [abs_of_neg hH]
        have h1 : m * Real.exp (-H) ≤ r₁ * Real.exp (-H) :=
          mul_le_mul_of_nonneg_right (min_le_left r₁ r₂) (Real.exp_pos (-H)).le
        have h2 : 0 ≤ r₂ * Real.exp H := mul_nonneg hr₂.le (Real.exp_pos H).le
        linarith
    have hquad : (1 / 2 : ℝ) * a * H ^ 2 ≤ A * |H| ^ 2 := by
      have hsq : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
      rw [hsq]
      have ha : a ≤ |a| := le_abs_self a
      dsimp [A]
      nlinarith [sq_nonneg |H|]
    have hlin : -(r₂ - r₁ + kₛ * μ) * H ≤ |r₂ - r₁ + kₛ * μ| * |H| := by
      calc -(r₂ - r₁ + kₛ * μ) * H
          ≤ |-(r₂ - r₁ + kₛ * μ) * H| := le_abs_self _
        _ = |r₂ - r₁ + kₛ * μ| * |H| := by rw [abs_mul, abs_neg]
    have hf_le : steadyStateExponent r₁ r₂ a kₛ μ H ≤ C - (1 / K) * |H| := by
      rw [steadyStateExponent_eq_exp_form]
      have hC_u := hC |H| (abs_nonneg H)
      have hB_eq : B * |H| = |r₂ - r₁ + kₛ * μ| * |H| + (1 / K) * |H| := by
        dsimp [B]
        ring
      linarith
    have hKf_le : K * steadyStateExponent r₁ r₂ a kₛ μ H ≤ K * C - 1 * |H| := by
      have hmul : K * steadyStateExponent r₁ r₂ a kₛ μ H ≤ K * (C - (1 / K) * |H|) :=
        mul_le_mul_of_nonneg_left hf_le hK.le
      have hKr : K * (C - (1 / K) * |H|) = K * C - 1 * |H| := by
        field_simp [hK.ne']
      linarith
    rw [hK_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdom : Integrable (fun H : ℝ ↦ Real.exp (K * C) * Real.exp (-(1 * |H|))) volume :=
    (TauCeti.integrable_exp_neg_mul_abs (a := 1) zero_lt_one).const_mul (Real.exp (K * C))
  have hmeas : Continuous (fun H : ℝ ↦ Real.exp (-steadyStateEnergy r₁ r₂ a kₛ μ D H)) := by
    simp only [steadyStateEnergy_apply, neg_mul, neg_neg, steadyStateExponent_def]
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun H ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hbound H

/-- Positivity of the normalizing Gibbs partition function `Z` for `steadyStateEnergy`. -/
theorem gibbsPartition_steadyStateEnergy_pos {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    0 < ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D) :=
  ProbabilityTheory.gibbsPartition_pos (integrable_exp_steadyStateEnergy hr₁ hr₂ hD hk)

/-- The stationary Fokker-Planck measure `steadyStateMeasure` is a probability measure on `ℝ`
whenever `0 < r₁`, `0 < r₂`, `0 < D`, and `kₛ ≠ 0`. -/
theorem isProbabilityMeasure_steadyStateMeasure {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    IsProbabilityMeasure (steadyStateMeasure r₁ r₂ a kₛ μ D) := by
  rw [steadyStateMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (integrable_exp_steadyStateEnergy hr₁ hr₂ hD hk)

/-- Integrability of the normalized stationary probability density `steadyStateDensity`. -/
theorem integrable_steadyStateDensity {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    Integrable (steadyStateDensity r₁ r₂ a kₛ μ D) volume := by
  have hZ :
      steadyStateDensity r₁ r₂ a kₛ μ D =
        fun H ↦ (ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D))⁻¹ *
          Real.exp (-steadyStateEnergy r₁ r₂ a kₛ μ D H) := by
    ext H
    rw [steadyStateDensity_apply, steadyStateEnergy_apply, neg_mul, neg_neg]
  rw [hZ]
  exact (integrable_exp_steadyStateEnergy hr₁ hr₂ hD hk).const_mul _

/-- Strict positivity of the normalized stationary probability density `steadyStateDensity`. -/
theorem steadyStateDensity_pos {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) (H : ℝ) :
    0 < steadyStateDensity r₁ r₂ a kₛ μ D H := by
  rw [steadyStateDensity_apply]
  have hZ := gibbsPartition_steadyStateEnergy_pos (a := a) (μ := μ) hr₁ hr₂ hD hk
  exact mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

/-- The normalized stationary probability density integrates to `1` over `ℝ`. -/
theorem integral_steadyStateDensity {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    ∫ H, steadyStateDensity r₁ r₂ a kₛ μ D H = 1 := by
  have hZ : 0 < ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D) :=
    gibbsPartition_steadyStateEnergy_pos hr₁ hr₂ hD hk
  have heq :
      steadyStateDensity r₁ r₂ a kₛ μ D =
        fun H ↦ (ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D))⁻¹ *
          Real.exp (-steadyStateEnergy r₁ r₂ a kₛ μ D H) := by
    ext H
    rw [steadyStateDensity_apply, steadyStateEnergy_apply, neg_mul, neg_neg]
  rw [heq, integral_const_mul, ← ProbabilityTheory.gibbsPartition_eq_integral]
  exact inv_mul_cancel₀ hZ.ne'

/-! ### Stationary Fokker-Planck verification and local extrema -/

/-- First derivative of the stationary probability density `P(H) = Z⁻¹ exp(K f(H))`:
`P'(H) = K h(H) P(H)`. -/
theorem hasDerivAt_steadyStateDensity (r₁ r₂ a kₛ μ D H : ℝ) :
    HasDerivAt (steadyStateDensity r₁ r₂ a kₛ μ D)
      (inverseNoiseScale D kₛ * stochasticDrift r₁ r₂ a kₛ μ H *
        steadyStateDensity r₁ r₂ a kₛ μ D H) H := by
  let Z := ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D)
  let K := inverseNoiseScale D kₛ
  have hP_eq : steadyStateDensity r₁ r₂ a kₛ μ D =
      fun x ↦ Z⁻¹ * Real.exp (K * steadyStateExponent r₁ r₂ a kₛ μ x) := by
    ext x
    exact steadyStateDensity_apply r₁ r₂ a kₛ μ D x
  have hf : HasDerivAt (steadyStateExponent r₁ r₂ a kₛ μ) (stochasticDrift r₁ r₂ a kₛ μ H) H :=
    (hasDerivAt_steadyStateExponent r₁ r₂ a kₛ μ H).congr_deriv
      (by rw [stochasticDrift_apply, sycophanticDrift_eq_hyp]; ring)
  have hKf : HasDerivAt (fun x ↦ K * steadyStateExponent r₁ r₂ a kₛ μ x)
      (K * stochasticDrift r₁ r₂ a kₛ μ H) H := hf.const_mul K
  have hexp : HasDerivAt (fun x ↦ Real.exp (K * steadyStateExponent r₁ r₂ a kₛ μ x))
      (Real.exp (K * steadyStateExponent r₁ r₂ a kₛ μ H) *
        (K * stochasticDrift r₁ r₂ a kₛ μ H)) H := hKf.exp
  have hmul : HasDerivAt (fun x ↦ Z⁻¹ * Real.exp (K * steadyStateExponent r₁ r₂ a kₛ μ x))
      (Z⁻¹ * (Real.exp (K * steadyStateExponent r₁ r₂ a kₛ μ H) *
        (K * stochasticDrift r₁ r₂ a kₛ μ H))) H := hexp.const_mul Z⁻¹
  rw [hP_eq]
  refine hmul.congr_deriv ?_
  dsimp [Z, K]
  ring

/-- Probability flux relation `(d/dH)(B P(H)) = A(H) P(H)` for `A = stochasticDrift` and
constant diffusion `B(H) = fokkerPlanckDiffusion D kₛ` when `D ≠ 0` and `kₛ ≠ 0`. -/
theorem hasDerivAt_fokkerPlanckFlux {D kₛ : ℝ} (hD : D ≠ 0) (hk : kₛ ≠ 0)
    (r₁ r₂ a μ H : ℝ) :
    HasDerivAt (fun x ↦ fokkerPlanckDiffusion D kₛ * steadyStateDensity r₁ r₂ a kₛ μ D x)
      (stochasticDrift r₁ r₂ a kₛ μ H * steadyStateDensity r₁ r₂ a kₛ μ D H) H := by
  have hP := (hasDerivAt_steadyStateDensity r₁ r₂ a kₛ μ D H).const_mul
    (fokkerPlanckDiffusion D kₛ)
  refine hP.congr_deriv ?_
  have hKB : inverseNoiseScale D kₛ * fokkerPlanckDiffusion D kₛ = 1 :=
    inverseNoiseScale_mul_fokkerPlanckDiffusion hD hk
  calc fokkerPlanckDiffusion D kₛ *
        (inverseNoiseScale D kₛ * stochasticDrift r₁ r₂ a kₛ μ H *
          steadyStateDensity r₁ r₂ a kₛ μ D H)
      = (inverseNoiseScale D kₛ * fokkerPlanckDiffusion D kₛ) *
          (stochasticDrift r₁ r₂ a kₛ μ H * steadyStateDensity r₁ r₂ a kₛ μ D H) := by ring
    _ = stochasticDrift r₁ r₂ a kₛ μ H * steadyStateDensity r₁ r₂ a kₛ μ D H := by
        rw [hKB, one_mul]

/-- The stationary density `steadyStateDensity` satisfies the stationary Fokker-Planck equation
`fokkerPlanckRHS (stochasticDrift r₁ r₂ a kₛ μ) (fun _ ↦ fokkerPlanckDiffusion D kₛ) P H = 0`
for all `H : ℝ` whenever `D ≠ 0` and `kₛ ≠ 0`. -/
theorem fokkerPlanckRHS_steadyStateDensity_eq_zero {D kₛ : ℝ} (hD : D ≠ 0) (hk : kₛ ≠ 0)
    (r₁ r₂ a μ H : ℝ) :
    fokkerPlanckRHS (stochasticDrift r₁ r₂ a kₛ μ) (fun _ ↦ fokkerPlanckDiffusion D kₛ)
      (steadyStateDensity r₁ r₂ a kₛ μ D) H = 0 := by
  rw [fokkerPlanckRHS_apply]
  have hflux :
      deriv (fun x ↦ fokkerPlanckDiffusion D kₛ * steadyStateDensity r₁ r₂ a kₛ μ D x) =
        fun x ↦ stochasticDrift r₁ r₂ a kₛ μ x * steadyStateDensity r₁ r₂ a kₛ μ D x :=
    deriv_eq fun x ↦ hasDerivAt_fokkerPlanckFlux hD hk r₁ r₂ a μ x
  rw [hflux]
  ring

/-- Because `exp` is strictly increasing and `Z > 0`, `K > 0`, local maxima of the stationary
probability density `P(H)` coincide with local maxima of the exponent `f(H)`. -/
theorem isLocalMax_steadyStateDensity_iff_steadyStateExponent {r₁ r₂ a kₛ μ D Hstar : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    IsLocalMax (steadyStateDensity r₁ r₂ a kₛ μ D) Hstar ↔
      IsLocalMax (steadyStateExponent r₁ r₂ a kₛ μ) Hstar := by
  have hZ_pos : 0 < ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D) :=
    gibbsPartition_steadyStateEnergy_pos hr₁ hr₂ hD hk
  have hK_pos : 0 < inverseNoiseScale D kₛ := inverseNoiseScale_pos hD hk
  have hinv_pos :
      0 < (ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D))⁻¹ :=
    inv_pos.mpr hZ_pos
  have heq : ∀ x : ℝ,
      (steadyStateDensity r₁ r₂ a kₛ μ D x ≤ steadyStateDensity r₁ r₂ a kₛ μ D Hstar) ↔
        (steadyStateExponent r₁ r₂ a kₛ μ x ≤ steadyStateExponent r₁ r₂ a kₛ μ Hstar) := by
    intro x
    rw [steadyStateDensity_apply, steadyStateDensity_apply,
      mul_le_mul_iff_right₀ hinv_pos, Real.exp_le_exp, mul_le_mul_iff_right₀ hK_pos]
  exact Filter.eventually_congr (Filter.Eventually.of_forall heq)

/-- Second-derivative test for a stationary density peak: if `f'(H*) = 0` and
`peakSecondDeriv r₁ r₂ a H* < 0`, then `H*` is a local maximum of `steadyStateDensity`. -/
theorem isLocalMax_steadyStateDensity_of_peakSecondDeriv_neg {r₁ r₂ a kₛ μ D Hstar : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0)
    (h2 : peakSecondDeriv r₁ r₂ a Hstar < 0)
    (h1 : deriv (steadyStateExponent r₁ r₂ a kₛ μ) Hstar = 0) :
    IsLocalMax (steadyStateDensity r₁ r₂ a kₛ μ D) Hstar := by
  refine (isLocalMax_steadyStateDensity_iff_steadyStateExponent hr₁ hr₂ hD hk).mpr ?_
  have hd2 :
      deriv (deriv (steadyStateExponent r₁ r₂ a kₛ μ)) Hstar = peakSecondDeriv r₁ r₂ a Hstar :=
    (hasDerivAt_deriv_steadyStateExponent r₁ r₂ a kₛ μ Hstar).deriv
  have hc : ContinuousAt (steadyStateExponent r₁ r₂ a kₛ μ) Hstar :=
    (hasDerivAt_steadyStateExponent r₁ r₂ a kₛ μ Hstar).continuousAt
  exact isLocalMax_of_deriv_deriv_neg (hd2.symm ▸ h2) h1 hc

/-! ### Peak residual equation, implicit peak curves, and sensitivity signs -/

/-- Stationarity residual `f'(H) = a H - (r₂ - r₁ + kₛ μ) - (r₂ - r₁) cosh H - (r₁ + r₂) sinh H`
determining candidate peak positions `H*`. -/
noncomputable def peakResidual (r₁ r₂ a kₛ μ H : ℝ) : ℝ :=
  a * H - (r₂ - r₁ + kₛ * μ) - (r₂ - r₁) * Real.cosh H - (r₁ + r₂) * Real.sinh H

/-- Unfolding identity for `peakResidual`. -/
theorem peakResidual_def (r₁ r₂ a kₛ μ : ℝ) :
    peakResidual r₁ r₂ a kₛ μ = fun H ↦
      a * H - (r₂ - r₁ + kₛ * μ) - (r₂ - r₁) * Real.cosh H - (r₁ + r₂) * Real.sinh H := by rfl

/-- Pointwise evaluation of `peakResidual`. -/
@[simp]
theorem peakResidual_apply (r₁ r₂ a kₛ μ H : ℝ) :
    peakResidual r₁ r₂ a kₛ μ H =
      a * H - (r₂ - r₁ + kₛ * μ) - (r₂ - r₁) * Real.cosh H - (r₁ + r₂) * Real.sinh H := by rfl

/-- The stationarity residual `peakResidual` coincides with `deriv (steadyStateExponent ...)`. -/
theorem peakResidual_eq_deriv_steadyStateExponent (r₁ r₂ a kₛ μ H : ℝ) :
    peakResidual r₁ r₂ a kₛ μ H = deriv (steadyStateExponent r₁ r₂ a kₛ μ) H := by
  rw [(hasDerivAt_steadyStateExponent r₁ r₂ a kₛ μ H).deriv, peakResidual_apply]

/-- The stationarity residual `peakResidual` coincides with `stochasticDrift`. -/
theorem peakResidual_eq_stochasticDrift (r₁ r₂ a kₛ μ H : ℝ) :
    peakResidual r₁ r₂ a kₛ μ H = stochasticDrift r₁ r₂ a kₛ μ H := by
  rw [peakResidual_eq_deriv_steadyStateExponent, deriv_steadyStateExponent_eq_stochasticDrift]

/-- If `peakResidual r₁ r₂ a kₛ μ H* = 0` and `peakSecondDeriv r₁ r₂ a H* < 0`, then `H*` is a
local maximum of `steadyStateDensity`. -/
theorem isLocalMax_steadyStateDensity_of_peakResidual_zero {r₁ r₂ a kₛ μ D Hstar : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0)
    (h0 : peakResidual r₁ r₂ a kₛ μ Hstar = 0)
    (h2 : peakSecondDeriv r₁ r₂ a Hstar < 0) :
    IsLocalMax (steadyStateDensity r₁ r₂ a kₛ μ D) Hstar :=
  isLocalMax_steadyStateDensity_of_peakSecondDeriv_neg hr₁ hr₂ hD hk h2
    ((peakResidual_eq_deriv_steadyStateExponent r₁ r₂ a kₛ μ Hstar).symm.trans h0)

private lemma implicit_curve_of_prod {F : ℝ × ℝ → ℝ} {x₀ H₀ c₁ c₂ : ℝ}
    (h0 : F (x₀, H₀) = 0) (hc₂ : c₂ ≠ 0)
    (hdF : HasStrictFDerivAt F
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, H₀)) :
    ∃ Hstar : ℝ → ℝ, Hstar x₀ = H₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x, Hstar x) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, H₀), F p = 0 ↔ Hstar p.1 = p.2) ∧
      HasDerivAt Hstar (-c₁ / c₂) x₀ := by
  let F' : ℝ × ℝ →L[ℝ] ℝ :=
    c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
  let f₂ : ℝ →L[ℝ] ℝ := F' ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let g₂ : ℝ →L[ℝ] ℝ := c₂⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hf₂_eq : f₂ = c₂ • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [f₂, F']
  have hfg : f₂ ∘L g₂ = ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [hf₂_eq]
    change c₂ * (c₂⁻¹ * 1) = 1
    field_simp [hc₂]
  have hgf : g₂ ∘L f₂ = ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [hf₂_eq]
    change c₂⁻¹ * (c₂ * 1) = 1
    field_simp [hc₂]
  have if₂ : f₂.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hfg hgf
  have hinv : f₂.inverse = g₂ := ContinuousLinearMap.inverse_eq hfg hgf
  let Hstar : ℝ → ℝ := hdF.implicitFunctionOfProdDomain if₂
  refine ⟨Hstar, ?_, ?_, ?_, ?_⟩
  · exact (hdF.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂).self_of_nhds.mp rfl
  · filter_upwards [hdF.eventually_apply_implicitFunctionOfProdDomain if₂] with x hx
    exact hx.trans h0
  · filter_upwards [hdF.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂] with p hp
    rwa [h0] at hp
  · have hd :=
        (hdF.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂).hasStrictDerivAt.hasDerivAt
    refine hd.congr_deriv ?_
    change (-(f₂.inverse ∘L (F' ∘L ContinuousLinearMap.inl ℝ ℝ ℝ))) 1 = -c₁ / c₂
    rw [hinv]
    simp [g₂, F', div_eq_inv_mul, mul_comm]

private lemma hasStrictFDerivAt_cosh_snd (x H : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ Real.cosh p.2)
      (Real.sinh H • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, H) := by
  simpa [Function.comp_def] using
    (Real.hasStrictDerivAt_cosh H).comp_hasStrictFDerivAt (x, H)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))

private lemma hasStrictFDerivAt_sinh_snd (x H : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ Real.sinh p.2)
      (Real.cosh H • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, H) := by
  simpa [Function.comp_def] using
    (Real.hasStrictDerivAt_sinh H).comp_hasStrictFDerivAt (x, H)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))

private lemma hasStrictFDerivAt_peakResidual_mu (r₁ r₂ a kₛ μ₀ H₀ : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a kₛ p.1 p.2)
      ((-kₛ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        peakSecondDeriv r₁ r₂ a H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ₀, H₀) := by
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ a * p.2)
      (a • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ₀, H₀) :=
    hasStrictFDerivAt_snd.const_mul a
  have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ r₂ - r₁ + kₛ * p.1)
      (kₛ • ContinuousLinearMap.fst ℝ ℝ ℝ) (μ₀, H₀) :=
    (hasStrictFDerivAt_fst.const_mul kₛ).const_add (r₂ - r₁)
  have h3 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (r₂ - r₁) * Real.cosh p.2)
      ((r₂ - r₁) • (Real.sinh H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (μ₀, H₀) :=
    (hasStrictFDerivAt_cosh_snd μ₀ H₀).const_mul (r₂ - r₁)
  have h4 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (r₁ + r₂) * Real.sinh p.2)
      ((r₁ + r₂) • (Real.cosh H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (μ₀, H₀) :=
    (hasStrictFDerivAt_sinh_snd μ₀ H₀).const_mul (r₁ + r₂)
  have hfun : (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a kₛ p.1 p.2) =
      fun p : ℝ × ℝ ↦
        a * p.2 - (r₂ - r₁ + kₛ * p.1) - (r₂ - r₁) * Real.cosh p.2 -
          (r₁ + r₂) * Real.sinh p.2 := by
    ext p
    exact peakResidual_apply r₁ r₂ a kₛ p.1 p.2
  rw [hfun]
  refine (((h1.sub h2).sub h3).sub h4).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp [peakSecondDeriv_apply]
  ring

private lemma hasStrictFDerivAt_peakResidual_ks (r₁ r₂ a kₛ₀ μ H₀ : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a p.1 μ p.2)
      ((-μ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        peakSecondDeriv r₁ r₂ a H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (kₛ₀, H₀) := by
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ a * p.2)
      (a • ContinuousLinearMap.snd ℝ ℝ ℝ) (kₛ₀, H₀) :=
    hasStrictFDerivAt_snd.const_mul a
  have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ r₂ - r₁ + p.1 * μ)
      (μ • ContinuousLinearMap.fst ℝ ℝ ℝ) (kₛ₀, H₀) :=
    (hasStrictFDerivAt_fst.mul_const μ).const_add (r₂ - r₁)
  have h3 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (r₂ - r₁) * Real.cosh p.2)
      ((r₂ - r₁) • (Real.sinh H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (kₛ₀, H₀) :=
    (hasStrictFDerivAt_cosh_snd kₛ₀ H₀).const_mul (r₂ - r₁)
  have h4 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (r₁ + r₂) * Real.sinh p.2)
      ((r₁ + r₂) • (Real.cosh H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (kₛ₀, H₀) :=
    (hasStrictFDerivAt_sinh_snd kₛ₀ H₀).const_mul (r₁ + r₂)
  have hfun : (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a p.1 μ p.2) =
      fun p : ℝ × ℝ ↦
        a * p.2 - (r₂ - r₁ + p.1 * μ) - (r₂ - r₁) * Real.cosh p.2 -
          (r₁ + r₂) * Real.sinh p.2 := by
    ext p
    exact peakResidual_apply r₁ r₂ a p.1 μ p.2
  rw [hfun]
  refine (((h1.sub h2).sub h3).sub h4).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp [peakSecondDeriv_apply]
  ring

private lemma hasStrictFDerivAt_peakResidual_a (r₁ r₂ a₀ kₛ μ H₀ : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ p.1 kₛ μ p.2)
      (H₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        peakSecondDeriv r₁ r₂ a₀ H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (a₀, H₀) := by
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
      (a₀ • ContinuousLinearMap.snd ℝ ℝ ℝ + H₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (a₀, H₀) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a₀, H₀))).fun_mul
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a₀, H₀)))
  have h2 : HasStrictFDerivAt (fun _ : ℝ × ℝ ↦ r₂ - r₁ + kₛ * μ) 0 (a₀, H₀) :=
    hasStrictFDerivAt_const (𝕜 := ℝ) (r₂ - r₁ + kₛ * μ) (a₀, H₀)
  have h3 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (r₂ - r₁) * Real.cosh p.2)
      ((r₂ - r₁) • (Real.sinh H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (a₀, H₀) :=
    (hasStrictFDerivAt_cosh_snd a₀ H₀).const_mul (r₂ - r₁)
  have h4 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (r₁ + r₂) * Real.sinh p.2)
      ((r₁ + r₂) • (Real.cosh H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (a₀, H₀) :=
    (hasStrictFDerivAt_sinh_snd a₀ H₀).const_mul (r₁ + r₂)
  have hfun : (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ p.1 kₛ μ p.2) =
      fun p : ℝ × ℝ ↦
        p.1 * p.2 - (r₂ - r₁ + kₛ * μ) - (r₂ - r₁) * Real.cosh p.2 -
          (r₁ + r₂) * Real.sinh p.2 := by
    ext p
    exact peakResidual_apply r₁ r₂ p.1 kₛ μ p.2
  rw [hfun]
  refine (((h1.sub h2).sub h3).sub h4).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp [peakSecondDeriv_apply]
  ring

/-- Implicit differentiation of any differentiable branch `Hstar(μ)` solving
`peakResidual r₁ r₂ a kₛ μ (Hstar μ) = 0` near `μ₀` gives
`dH*/dμ = kₛ / peakSecondDeriv r₁ r₂ a H₀`. -/
theorem hasDerivAt_peakCurve_mu {r₁ r₂ a kₛ μ₀ H₀ : ℝ} {Hstar : ℝ → ℝ}
    (hH₀ : Hstar μ₀ = H₀) (hdiff : DifferentiableAt ℝ Hstar μ₀)
    (heq : ∀ᶠ μ in 𝓝 μ₀, peakResidual r₁ r₂ a kₛ μ (Hstar μ) = 0)
    (h2 : peakSecondDeriv r₁ r₂ a H₀ ≠ 0) :
    HasDerivAt Hstar (kₛ / peakSecondDeriv r₁ r₂ a H₀) μ₀ := by
  let G : ℝ → ℝ := fun μ ↦ peakResidual r₁ r₂ a kₛ μ (Hstar μ)
  have hd_prod : HasDerivAt (fun μ ↦ (μ, Hstar μ)) (1, deriv Hstar μ₀) μ₀ :=
    (hasDerivAt_id μ₀).prodMk hdiff.hasDerivAt
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a kₛ p.1 p.2)
      ((-kₛ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        peakSecondDeriv r₁ r₂ a H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ₀, H₀) :=
    (hasStrictFDerivAt_peakResidual_mu r₁ r₂ a kₛ μ₀ H₀).hasFDerivAt
  have hdG : HasDerivAt G
      ((-kₛ) + peakSecondDeriv r₁ r₂ a H₀ * deriv Hstar μ₀) μ₀ := by
    have hcomp := hdF.comp_hasDerivAt_of_eq μ₀ hd_prod (by rw [hH₀])
    refine hcomp.congr_deriv ?_
    simp
  have hdG0 : HasDerivAt G 0 μ₀ :=
    (hasDerivAt_const μ₀ (0 : ℝ)).congr_of_eventuallyEq (heq.mono fun _ hx ↦ hx)
  have hrel : -kₛ + peakSecondDeriv r₁ r₂ a H₀ * deriv Hstar μ₀ = 0 := hdG.unique hdG0
  have hderiv : deriv Hstar μ₀ = kₛ / peakSecondDeriv r₁ r₂ a H₀ := by
    exact (eq_div_iff h2).mpr (by linarith)
  exact hderiv ▸ hdiff.hasDerivAt

/-- Existence and local uniqueness of the implicit peak branch `Hstar(μ)` around `(μ₀, H₀)`
via the implicit function theorem on a product domain. -/
theorem exists_peakCurve_mu {r₁ r₂ a kₛ μ₀ H₀ : ℝ}
    (h0 : peakResidual r₁ r₂ a kₛ μ₀ H₀ = 0)
    (h2 : peakSecondDeriv r₁ r₂ a H₀ ≠ 0) :
    ∃ Hstar : ℝ → ℝ, Hstar μ₀ = H₀ ∧
      (∀ᶠ μ in 𝓝 μ₀, peakResidual r₁ r₂ a kₛ μ (Hstar μ) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (μ₀, H₀), peakResidual r₁ r₂ a kₛ p.1 p.2 = 0 ↔ Hstar p.1 = p.2) ∧
      HasDerivAt Hstar (kₛ / peakSecondDeriv r₁ r₂ a H₀) μ₀ := by
  obtain ⟨Hstar, hH0, hev, hev_iff, hderiv⟩ := implicit_curve_of_prod
    (F := fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a kₛ p.1 p.2) h0 h2
    (hasStrictFDerivAt_peakResidual_mu r₁ r₂ a kₛ μ₀ H₀)
  exact ⟨Hstar, hH0, hev, hev_iff, by simpa using hderiv⟩

/-- Sensitivity trichotomy of the peak position `H*(μ)` with respect to source authenticity `μ`
at a non-degenerate local maximum (`peakSecondDeriv < 0`). -/
theorem sensitivity_mu_sign {r₁ r₂ a kₛ μ₀ H₀ : ℝ} {Hstar : ℝ → ℝ}
    (h2 : peakSecondDeriv r₁ r₂ a H₀ < 0)
    (hderiv : HasDerivAt Hstar (kₛ / peakSecondDeriv r₁ r₂ a H₀) μ₀) :
    (0 < kₛ → deriv Hstar μ₀ < 0) ∧
      (kₛ < 0 → 0 < deriv Hstar μ₀) ∧
      (kₛ = 0 → deriv Hstar μ₀ = 0) := by
  rw [hderiv.deriv]
  refine ⟨fun hk ↦ div_neg_of_pos_of_neg hk h2, fun hk ↦ div_pos_of_neg_of_neg hk h2,
    fun hk ↦ by rw [hk, zero_div]⟩

/-- Near a strict local maximum (`peakSecondDeriv < 0`), every point on the implicit peak curve
`Hstar(μ)` remains a local maximum of `steadyStateDensity`. -/
theorem eventually_isLocalMax_peakCurve_mu {r₁ r₂ a kₛ μ₀ H₀ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0)
    {Hstar : ℝ → ℝ} (hH₀ : Hstar μ₀ = H₀) (hcont : ContinuousAt Hstar μ₀)
    (heq : ∀ᶠ μ in 𝓝 μ₀, peakResidual r₁ r₂ a kₛ μ (Hstar μ) = 0)
    (h2 : peakSecondDeriv r₁ r₂ a H₀ < 0) :
    ∀ᶠ μ in 𝓝 μ₀, IsLocalMax (steadyStateDensity r₁ r₂ a kₛ μ D) (Hstar μ) := by
  have hcont_sd : Continuous (peakSecondDeriv r₁ r₂ a) := by
    rw [peakSecondDeriv_def]
    fun_prop
  have hcomp_cont : ContinuousAt (fun μ ↦ peakSecondDeriv r₁ r₂ a (Hstar μ)) μ₀ :=
    hcont_sd.continuousAt.comp hcont
  have h2_ev : ∀ᶠ μ in 𝓝 μ₀, peakSecondDeriv r₁ r₂ a (Hstar μ) < 0 := by
    refine hcomp_cont.eventually (Iio_mem_nhds ?_)
    dsimp only
    rwa [hH₀]
  filter_upwards [heq, h2_ev] with μ hμ0 hμ2
  exact isLocalMax_steadyStateDensity_of_peakResidual_zero hr₁ hr₂ hD hk hμ0 hμ2

/-- Implicit differentiation of any differentiable branch `Hstar(kₛ)` solving
`peakResidual r₁ r₂ a kₛ μ (Hstar kₛ) = 0` near `kₛ₀` gives
`dH*/dkₛ = μ / peakSecondDeriv r₁ r₂ a H₀`. -/
theorem hasDerivAt_peakCurve_ks {r₁ r₂ a kₛ₀ μ H₀ : ℝ} {Hstar : ℝ → ℝ}
    (hH₀ : Hstar kₛ₀ = H₀) (hdiff : DifferentiableAt ℝ Hstar kₛ₀)
    (heq : ∀ᶠ kₛ in 𝓝 kₛ₀, peakResidual r₁ r₂ a kₛ μ (Hstar kₛ) = 0)
    (h2 : peakSecondDeriv r₁ r₂ a H₀ ≠ 0) :
    HasDerivAt Hstar (μ / peakSecondDeriv r₁ r₂ a H₀) kₛ₀ := by
  let G : ℝ → ℝ := fun kₛ ↦ peakResidual r₁ r₂ a kₛ μ (Hstar kₛ)
  have hd_prod : HasDerivAt (fun kₛ ↦ (kₛ, Hstar kₛ)) (1, deriv Hstar kₛ₀) kₛ₀ :=
    (hasDerivAt_id kₛ₀).prodMk hdiff.hasDerivAt
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a p.1 μ p.2)
      ((-μ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        peakSecondDeriv r₁ r₂ a H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (kₛ₀, H₀) :=
    (hasStrictFDerivAt_peakResidual_ks r₁ r₂ a kₛ₀ μ H₀).hasFDerivAt
  have hdG : HasDerivAt G
      ((-μ) + peakSecondDeriv r₁ r₂ a H₀ * deriv Hstar kₛ₀) kₛ₀ := by
    have hcomp := hdF.comp_hasDerivAt_of_eq kₛ₀ hd_prod (by rw [hH₀])
    refine hcomp.congr_deriv ?_
    simp
  have hdG0 : HasDerivAt G 0 kₛ₀ :=
    (hasDerivAt_const kₛ₀ (0 : ℝ)).congr_of_eventuallyEq (heq.mono fun _ hx ↦ hx)
  have hrel : -μ + peakSecondDeriv r₁ r₂ a H₀ * deriv Hstar kₛ₀ = 0 := hdG.unique hdG0
  have hderiv : deriv Hstar kₛ₀ = μ / peakSecondDeriv r₁ r₂ a H₀ := by
    exact (eq_div_iff h2).mpr (by linarith)
  exact hderiv ▸ hdiff.hasDerivAt

/-- Existence and local uniqueness of the implicit peak branch `Hstar(kₛ)` around `(kₛ₀, H₀)`
via the implicit function theorem on a product domain. -/
theorem exists_peakCurve_ks {r₁ r₂ a kₛ₀ μ H₀ : ℝ}
    (h0 : peakResidual r₁ r₂ a kₛ₀ μ H₀ = 0)
    (h2 : peakSecondDeriv r₁ r₂ a H₀ ≠ 0) :
    ∃ Hstar : ℝ → ℝ, Hstar kₛ₀ = H₀ ∧
      (∀ᶠ kₛ in 𝓝 kₛ₀, peakResidual r₁ r₂ a kₛ μ (Hstar kₛ) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (kₛ₀, H₀), peakResidual r₁ r₂ a p.1 μ p.2 = 0 ↔ Hstar p.1 = p.2) ∧
      HasDerivAt Hstar (μ / peakSecondDeriv r₁ r₂ a H₀) kₛ₀ := by
  obtain ⟨Hstar, hH0, hev, hev_iff, hderiv⟩ := implicit_curve_of_prod
    (F := fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ a p.1 μ p.2) h0 h2
    (hasStrictFDerivAt_peakResidual_ks r₁ r₂ a kₛ₀ μ H₀)
  exact ⟨Hstar, hH0, hev, hev_iff, by simpa using hderiv⟩

/-- Sensitivity trichotomy of the peak position `H*(kₛ)` with respect to source importance `kₛ`
at a non-degenerate local maximum (`peakSecondDeriv < 0`). -/
theorem sensitivity_ks_sign {r₁ r₂ a kₛ₀ μ H₀ : ℝ} {Hstar : ℝ → ℝ}
    (h2 : peakSecondDeriv r₁ r₂ a H₀ < 0)
    (hderiv : HasDerivAt Hstar (μ / peakSecondDeriv r₁ r₂ a H₀) kₛ₀) :
    (0 < μ → deriv Hstar kₛ₀ < 0) ∧
      (μ < 0 → 0 < deriv Hstar kₛ₀) ∧
      (μ = 0 → deriv Hstar kₛ₀ = 0) := by
  rw [hderiv.deriv]
  refine ⟨fun hμ ↦ div_neg_of_pos_of_neg hμ h2, fun hμ ↦ div_pos_of_neg_of_neg hμ h2,
    fun hμ ↦ by rw [hμ, zero_div]⟩

/-- Implicit differentiation of any differentiable branch `Hstar(a)` solving
`peakResidual r₁ r₂ a kₛ μ (Hstar a) = 0` near `a₀` gives
`dH*/da = -H₀ / peakSecondDeriv r₁ r₂ a₀ H₀`. -/
theorem hasDerivAt_peakCurve_a {r₁ r₂ a₀ kₛ μ H₀ : ℝ} {Hstar : ℝ → ℝ}
    (hH₀ : Hstar a₀ = H₀) (hdiff : DifferentiableAt ℝ Hstar a₀)
    (heq : ∀ᶠ a in 𝓝 a₀, peakResidual r₁ r₂ a kₛ μ (Hstar a) = 0)
    (h2 : peakSecondDeriv r₁ r₂ a₀ H₀ ≠ 0) :
    HasDerivAt Hstar (-H₀ / peakSecondDeriv r₁ r₂ a₀ H₀) a₀ := by
  let G : ℝ → ℝ := fun a ↦ peakResidual r₁ r₂ a kₛ μ (Hstar a)
  have hd_prod : HasDerivAt (fun a ↦ (a, Hstar a)) (1, deriv Hstar a₀) a₀ :=
    (hasDerivAt_id a₀).prodMk hdiff.hasDerivAt
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ p.1 kₛ μ p.2)
      (H₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        peakSecondDeriv r₁ r₂ a₀ H₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (a₀, H₀) :=
    (hasStrictFDerivAt_peakResidual_a r₁ r₂ a₀ kₛ μ H₀).hasFDerivAt
  have hdG : HasDerivAt G
      (H₀ + peakSecondDeriv r₁ r₂ a₀ H₀ * deriv Hstar a₀) a₀ := by
    have hcomp := hdF.comp_hasDerivAt_of_eq a₀ hd_prod (by rw [hH₀])
    refine hcomp.congr_deriv ?_
    simp
  have hdG0 : HasDerivAt G 0 a₀ :=
    (hasDerivAt_const a₀ (0 : ℝ)).congr_of_eventuallyEq (heq.mono fun _ hx ↦ hx)
  have hrel : H₀ + peakSecondDeriv r₁ r₂ a₀ H₀ * deriv Hstar a₀ = 0 := hdG.unique hdG0
  have hderiv : deriv Hstar a₀ = -H₀ / peakSecondDeriv r₁ r₂ a₀ H₀ := by
    exact (eq_div_iff h2).mpr (by linarith)
  exact hderiv ▸ hdiff.hasDerivAt

/-- Existence and local uniqueness of the implicit peak branch `Hstar(a)` around `(a₀, H₀)`
via the implicit function theorem on a product domain. -/
theorem exists_peakCurve_a {r₁ r₂ a₀ kₛ μ H₀ : ℝ}
    (h0 : peakResidual r₁ r₂ a₀ kₛ μ H₀ = 0)
    (h2 : peakSecondDeriv r₁ r₂ a₀ H₀ ≠ 0) :
    ∃ Hstar : ℝ → ℝ, Hstar a₀ = H₀ ∧
      (∀ᶠ a in 𝓝 a₀, peakResidual r₁ r₂ a kₛ μ (Hstar a) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (a₀, H₀), peakResidual r₁ r₂ p.1 kₛ μ p.2 = 0 ↔ Hstar p.1 = p.2) ∧
      HasDerivAt Hstar (-H₀ / peakSecondDeriv r₁ r₂ a₀ H₀) a₀ := by
  obtain ⟨Hstar, hH0, hev, hev_iff, hderiv⟩ := implicit_curve_of_prod
    (F := fun p : ℝ × ℝ ↦ peakResidual r₁ r₂ p.1 kₛ μ p.2) h0 h2
    (hasStrictFDerivAt_peakResidual_a r₁ r₂ a₀ kₛ μ H₀)
  exact ⟨Hstar, hH0, hev, hev_iff, hderiv⟩

/-- Sensitivity trichotomy of the peak position `H*(a)` with respect to sycophantic feedback
gain `a` at a non-degenerate local maximum (`peakSecondDeriv < 0`): positive feedback deepens the
existing conviction side. -/
theorem sensitivity_a_sign {r₁ r₂ a₀ H₀ : ℝ} {Hstar : ℝ → ℝ}
    (h2 : peakSecondDeriv r₁ r₂ a₀ H₀ < 0)
    (hderiv : HasDerivAt Hstar (-H₀ / peakSecondDeriv r₁ r₂ a₀ H₀) a₀) :
    (0 < H₀ → 0 < deriv Hstar a₀) ∧
      (H₀ < 0 → deriv Hstar a₀ < 0) ∧
      (H₀ = 0 → deriv Hstar a₀ = 0) := by
  rw [hderiv.deriv]
  refine ⟨fun hH ↦ div_pos_of_neg_of_neg (neg_lt_zero.mpr hH) h2,
    fun hH ↦ div_neg_of_pos_of_neg (neg_pos.mpr hH) h2,
    fun hH ↦ by rw [hH, neg_zero, zero_div]⟩

/-! ### Mitigation via source authenticity, human-bot pairings, and benchmark witness -/

/-- Monotone likelihood-ratio identity comparing the stationary densities at source means `μ₁`
and `μ₂`: the ratio `P_{μ₂}(H) / P_{μ₁}(H)` is proportional to `exp (-K kₛ (μ₂ - μ₁) H)`. -/
theorem steadyStateDensity_ratio_mu {r₁ r₂ a kₛ μ₁ μ₂ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) (H : ℝ) :
    steadyStateDensity r₁ r₂ a kₛ μ₂ D H =
      (ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ₁ D) /
        ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ₂ D)) *
        Real.exp (-(inverseNoiseScale D kₛ * kₛ * (μ₂ - μ₁)) * H) *
        steadyStateDensity r₁ r₂ a kₛ μ₁ D H := by
  have hZ₁ : 0 < ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ₁ D) :=
    gibbsPartition_steadyStateEnergy_pos hr₁ hr₂ hD hk
  have hZ₂ : 0 < ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ₂ D) :=
    gibbsPartition_steadyStateEnergy_pos hr₁ hr₂ hD hk
  rw [steadyStateDensity_apply, steadyStateDensity_apply]
  have hexp_diff :
      inverseNoiseScale D kₛ * steadyStateExponent r₁ r₂ a kₛ μ₂ H =
        inverseNoiseScale D kₛ * steadyStateExponent r₁ r₂ a kₛ μ₁ H +
          (-(inverseNoiseScale D kₛ * kₛ * (μ₂ - μ₁)) * H) := by
    rw [steadyStateExponent_apply, steadyStateExponent_apply]
    ring
  rw [hexp_diff, Real.exp_add]
  field_simp [hZ₁.ne', hZ₂.ne']

/-- Real delusional-tail probability `(steadyStateMeasure ...).real (Ioi 0)` equals the Lebesgue
integral of `steadyStateDensity` over `(0, ∞)`. -/
theorem steadyStateMeasure_real_Ioi_eq_integral {r₁ r₂ a kₛ μ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : kₛ ≠ 0) :
    (steadyStateMeasure r₁ r₂ a kₛ μ D).real (Set.Ioi 0) =
      ∫ H in Set.Ioi 0, steadyStateDensity r₁ r₂ a kₛ μ D H := by
  have hint := (integrable_steadyStateDensity (a := a) (μ := μ) hr₁ hr₂ hD hk).integrableOn
    (s := Set.Ioi 0)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] steadyStateDensity r₁ r₂ a kₛ μ D :=
    Filter.Eventually.of_forall fun H ↦ (steadyStateDensity_pos hr₁ hr₂ hD hk H).le
  rw [MeasureTheory.measureReal_def, steadyStateMeasure_def,
    ProbabilityTheory.gibbsPosterior_apply _ _ measurableSet_Ioi]
  simp_rw [← steadyStateDensity_def]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg_of_ae hnn)]

/-- Increasing source authenticity `μ₁ < μ₂` with positive source weight `kₛ > 0` strictly
reduces the real delusional-tail probability `∫_0^∞ P(H) dH`. -/
theorem steadyStateMeasure_real_tail_neg_shift {r₁ r₂ a kₛ μ₁ μ₂ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : 0 < kₛ) (hμ : μ₁ < μ₂) :
    (steadyStateMeasure r₁ r₂ a kₛ μ₂ D).real (Set.Ioi 0) <
      (steadyStateMeasure r₁ r₂ a kₛ μ₁ D).real (Set.Ioi 0) := by
  have hk_ne : kₛ ≠ 0 := hk.ne'
  let P₁ : ℝ → ℝ := steadyStateDensity r₁ r₂ a kₛ μ₁ D
  let P₂ : ℝ → ℝ := steadyStateDensity r₁ r₂ a kₛ μ₂ D
  let Z₁ := ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ₁ D)
  let Z₂ := ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ₂ D)
  let c : ℝ := Z₁ / Z₂
  let δ : ℝ := inverseNoiseScale D kₛ * kₛ * (μ₂ - μ₁)
  have hZ₁ : 0 < Z₁ := gibbsPartition_steadyStateEnergy_pos hr₁ hr₂ hD hk_ne
  have hZ₂ : 0 < Z₂ := gibbsPartition_steadyStateEnergy_pos hr₁ hr₂ hD hk_ne
  have hc : 0 < c := div_pos hZ₁ hZ₂
  have hK : 0 < inverseNoiseScale D kₛ := inverseNoiseScale_pos hD hk_ne
  have hδ : 0 < δ := mul_pos (mul_pos hK hk) (sub_pos.mpr hμ)
  have hratio : ∀ H : ℝ, P₂ H = c * Real.exp (-δ * H) * P₁ H :=
    fun H ↦ steadyStateDensity_ratio_mu hr₁ hr₂ hD hk_ne H
  have hI₁ : Integrable P₁ volume := integrable_steadyStateDensity hr₁ hr₂ hD hk_ne
  have hI₂ : Integrable P₂ volume := integrable_steadyStateDensity hr₁ hr₂ hD hk_ne
  let p₁ : ℝ := ∫ H in Set.Ioi 0, P₁ H
  let q₁ : ℝ := ∫ H in Set.Iic 0, P₁ H
  let p₂ : ℝ := ∫ H in Set.Ioi 0, P₂ H
  let q₂ : ℝ := ∫ H in Set.Iic 0, P₂ H
  have hpq₁ : q₁ + p₁ = 1 := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hI₁.integrableOn hI₁.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    exact integral_steadyStateDensity hr₁ hr₂ hD hk_ne
  have hpq₂ : q₂ + p₂ = 1 := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hI₂.integrableOn hI₂.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    exact integral_steadyStateDensity hr₁ hr₂ hD hk_ne
  have hp₁_pos : 0 < p₁ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] P₁ :=
      Filter.Eventually.of_forall fun H ↦ (steadyStateDensity_pos hr₁ hr₂ hD hk_ne H).le
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hI₁.integrableOn).mpr ?_
    have hsupp : Function.support P₁ ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext H
      simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(steadyStateDensity_pos hr₁ hr₂ hD hk_ne H).ne', h⟩⟩
    rw [hsupp, Real.volume_Ioi]
    simp
  have hq₁_pos : 0 < q₁ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Iic 0)] P₁ :=
      Filter.Eventually.of_forall fun H ↦ (steadyStateDensity_pos hr₁ hr₂ hD hk_ne H).le
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hI₁.integrableOn).mpr ?_
    have hsupp : Function.support P₁ ∩ Set.Iic 0 = Set.Iic 0 := by
      ext H
      simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Iic]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(steadyStateDensity_pos hr₁ hr₂ hD hk_ne H).ne', h⟩⟩
    rw [hsupp, Real.volume_Iic]
    simp
  have hp_lt : p₂ < c * p₁ := by
    let g : ℝ → ℝ := fun H ↦ c * P₁ H - P₂ H
    have hg_pos : ∀ H ∈ Set.Ioi (0 : ℝ), 0 < g H := by
      intro H hH
      have hP₁H : 0 < P₁ H := steadyStateDensity_pos hr₁ hr₂ hD hk_ne H
      have hexp_lt : Real.exp (-δ * H) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hH])
      have hP₂H : P₂ H = c * Real.exp (-δ * H) * P₁ H := hratio H
      dsimp [g]
      rw [hP₂H]
      nlinarith [mul_pos hc hP₁H]
    have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
      (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun H hH ↦ (hg_pos H hH).le)
    have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
      (hI₁.integrableOn.const_mul c).sub hI₂.integrableOn
    have hg_pos_int : 0 < ∫ H in Set.Ioi 0, g H := by
      refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support g ∩ Set.Ioi 0 :=
        fun H hH ↦ ⟨(hg_pos H hH).ne', hH⟩
      have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by rw [Real.volume_Ioi]; simp
      exact lt_of_lt_of_le hvol (measure_mono hsub)
    have hg_eq : ∫ H in Set.Ioi 0, g H = c * p₁ - p₂ := by
      dsimp [g, p₁, p₂]
      rw [integral_sub (hI₁.integrableOn.const_mul c) hI₂.integrableOn, integral_const_mul]
    linarith
  have hq_le : c * q₁ ≤ q₂ := by
    have hle : ∀ H ∈ Set.Iic (0 : ℝ), c * P₁ H ≤ P₂ H := by
      intro H hH
      have hP₁H : 0 < P₁ H := steadyStateDensity_pos hr₁ hr₂ hD hk_ne H
      have hexp_ge : 1 ≤ Real.exp (-δ * H) :=
        Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hδ.le) hH)
      rw [hratio H]
      nlinarith [mul_pos hc hP₁H]
    have hmono := MeasureTheory.setIntegral_mono_on (hI₁.integrableOn.const_mul c)
      hI₂.integrableOn measurableSet_Iic hle
    rw [integral_const_mul] at hmono
    exact hmono
  have hprod : p₂ * q₁ < p₁ * q₂ := by
    have h1 : p₂ * q₁ < (c * p₁) * q₁ := mul_lt_mul_of_pos_right hp_lt hq₁_pos
    have h2 : p₁ * (c * q₁) ≤ p₁ * q₂ := mul_le_mul_of_nonneg_left hq_le hp₁_pos.le
    linarith
  have hlt : p₂ < p₁ := by
    have hq₁_eq : q₁ = 1 - p₁ := by linarith
    have hq₂_eq : q₂ = 1 - p₂ := by linarith
    rw [hq₁_eq, hq₂_eq] at hprod
    linarith
  rw [steadyStateMeasure_real_Ioi_eq_integral hr₁ hr₂ hD hk_ne,
    steadyStateMeasure_real_Ioi_eq_integral hr₁ hr₂ hD hk_ne]
  exact hlt

/-- Increasing source authenticity `μ₁ < μ₂` with positive source weight `kₛ > 0` strictly
reduces the delusional-tail probability `steadyStateMeasure ... (Ioi 0)`. -/
theorem steadyStateMeasure_tail_neg_shift {r₁ r₂ a kₛ μ₁ μ₂ D : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D) (hk : 0 < kₛ) (hμ : μ₁ < μ₂) :
    steadyStateMeasure r₁ r₂ a kₛ μ₂ D (Set.Ioi 0) <
      steadyStateMeasure r₁ r₂ a kₛ μ₁ D (Set.Ioi 0) := by
  have hk_ne : kₛ ≠ 0 := hk.ne'
  have : IsProbabilityMeasure (steadyStateMeasure r₁ r₂ a kₛ μ₁ D) :=
    isProbabilityMeasure_steadyStateMeasure hr₁ hr₂ hD hk_ne
  have : IsProbabilityMeasure (steadyStateMeasure r₁ r₂ a kₛ μ₂ D) :=
    isProbabilityMeasure_steadyStateMeasure hr₁ hr₂ hD hk_ne
  have hreal := steadyStateMeasure_real_tail_neg_shift (a := a) hr₁ hr₂ hD hk hμ
  rwa [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- A factual sycophantic bot (`μ(H) = -b H` with `b > 0` and `kₛ > 0`) turns source weighting
into positive feedback, yielding effective drift `sycophanticDrift` with strictly larger gain
`a < a + kₛ * b`. -/
theorem factualSycophantic_amplifies_gain {r₁ r₂ a kₛ b : ℝ} (hk : 0 < kₛ) (hb : 0 < b) :
    (∀ H : ℝ,
      stochasticDrift r₁ r₂ a kₛ (factualSycophanticMean b H) H =
        sycophanticDrift r₁ r₂ (a + kₛ * b) H) ∧
      a < a + kₛ * b :=
  ⟨fun H ↦ stochasticDrift_factualSycophanticMean r₁ r₂ a kₛ b H,
    lt_add_of_pos_right a (mul_pos hk hb)⟩

/-- Even when the direct sycophantic gain is below or at the symmetric pitchfork threshold
`a ≤ 2 * r`, a factual sycophantic bot with `(2 * r - a) / kₛ < b` pushes the effective feedback
gain past `2 * r` and reverses the derivative of the effective drift at `H = 0` from nonpositive
to strictly positive. -/
theorem factualSycophantic_crosses_pitchfork {r a kₛ b : ℝ}
    (hk : 0 < kₛ) (ha : a ≤ 2 * r) (hb : (2 * r - a) / kₛ < b) :
    2 * r < a + kₛ * b ∧
      deriv (sycophanticDrift r r a) 0 ≤ 0 ∧
      0 < deriv (fun H ↦ stochasticDrift r r a kₛ (factualSycophanticMean b H) H) 0 := by
  have hgain : 2 * r < a + kₛ * b := by
    have hmul : 2 * r - a < kₛ * b := by
      have h := (div_lt_iff₀ hk).mp hb
      linarith
    linarith
  have hd_det : deriv (sycophanticDrift r r a) 0 ≤ 0 := by
    rw [deriv_sycophanticDrift_eq_hyp, Real.sinh_zero, Real.cosh_zero]
    linarith
  have heff : (fun H ↦ stochasticDrift r r a kₛ (factualSycophanticMean b H) H) =
      sycophanticDrift r r (a + kₛ * b) :=
    funext fun H ↦ stochasticDrift_factualSycophanticMean r r a kₛ b H
  have hd_eff :
      0 < deriv (fun H ↦ stochasticDrift r r a kₛ (factualSycophanticMean b H) H) 0 := by
    rw [heff, deriv_sycophanticDrift_eq_hyp, Real.sinh_zero, Real.cosh_zero]
    linarith
  exact ⟨hgain, hd_det, hd_eff⟩

/-- Concrete non-vacuity benchmark witness (`r₁ = 0.51`, `r₂ = 0.49`, `D = 0.5`, `kₛ = 0.5`,
`a = 0.5`, `μ = 1`) verifying that the parameter hypotheses are jointly satisfiable and admit an
objective local maximum `H₀ ∈ (-3, 0)` of `steadyStateDensity` with `peakResidual = 0` and
`peakSecondDeriv < 0`. -/
theorem benchmark_peak_witness :
    let r₁ : ℝ := 51 / 100
    let r₂ : ℝ := 49 / 100
    let D : ℝ := 1 / 2
    let kₛ : ℝ := 1 / 2
    let a : ℝ := 1 / 2
    let μ : ℝ := 1
    0 < r₁ ∧ 0 < r₂ ∧ 0 < D ∧ kₛ ≠ 0 ∧
      ∃ H₀ ∈ Set.Icc (-3 : ℝ) 0,
        H₀ < 0 ∧
        peakResidual r₁ r₂ a kₛ μ H₀ = 0 ∧
        peakSecondDeriv r₁ r₂ a H₀ < 0 ∧
        IsLocalMax (steadyStateDensity r₁ r₂ a kₛ μ D) H₀ := by
  intro r₁ r₂ D kₛ a μ
  have hr₁ : 0 < r₁ := by norm_num [r₁]
  have hr₂ : 0 < r₂ := by norm_num [r₂]
  have hD : 0 < D := by norm_num [D]
  have hk : kₛ ≠ 0 := by norm_num [kₛ]
  refine ⟨hr₁, hr₂, hD, hk, ?_⟩
  let f : ℝ → ℝ := peakResidual r₁ r₂ a kₛ μ
  have hf_cont : Continuous f := by
    simp only [f, peakResidual_def]
    fun_prop
  have hf_at_0 : f 0 < 0 := by
    dsimp [f, r₁, r₂, a, kₛ, μ]
    rw [peakResidual_apply, Real.cosh_zero, Real.sinh_zero]
    norm_num
  have hf_at_neg3 : 0 < f (-3) := by
    have hexp1 : 2 ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp3 : 8 ≤ Real.exp 3 := by
      have h : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
      rw [← Real.exp_nat_mul] at h
      norm_num at h
      exact h
    have hexp_neg3 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hsinh3 : (7 : ℝ) / 2 ≤ Real.sinh 3 := by
      rw [Real.sinh_eq]
      linarith
    have hcosh3 : 0 ≤ Real.cosh 3 := (Real.cosh_pos 3).le
    have hsinh_neg3 : Real.sinh (-3) = -Real.sinh 3 := Real.sinh_neg 3
    have hcosh_neg3 : Real.cosh (-3) = Real.cosh 3 := Real.cosh_neg 3
    dsimp [f, r₁, r₂, a, kₛ, μ]
    rw [peakResidual_apply, hsinh_neg3, hcosh_neg3]
    linarith
  have hivt : (0 : ℝ) ∈ f '' Set.Icc (-3 : ℝ) 0 := by
    refine intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ 0) hf_cont.continuousOn ?_
    exact ⟨hf_at_0.le, hf_at_neg3.le⟩
  obtain ⟨H₀, hH₀_mem, hH₀_eq⟩ := hivt
  have hH₀_neg : H₀ < 0 := by
    refine lt_of_le_of_ne hH₀_mem.2 ?_
    intro hzero
    rw [hzero] at hH₀_eq
    linarith [hf_at_0]
  have h2 : peakSecondDeriv r₁ r₂ a H₀ < 0 := by
    have hsinh_lt_cosh : Real.sinh H₀ < Real.cosh H₀ := by
      rw [Real.cosh_eq, Real.sinh_eq]
      linarith [Real.exp_pos (-H₀)]
    have hcosh_ge : 1 ≤ Real.cosh H₀ := Real.one_le_cosh H₀
    dsimp [r₁, r₂, a]
    rw [peakSecondDeriv_apply]
    linarith
  have hmax : IsLocalMax (steadyStateDensity r₁ r₂ a kₛ μ D) H₀ :=
    isLocalMax_steadyStateDensity_of_peakResidual_zero hr₁ hr₂ hD hk hH₀_eq h2
  exact ⟨H₀, hH₀_mem, hH₀_neg, hH₀_eq, h2, hmax⟩

end Papers.arxiv_2606_20718

end
