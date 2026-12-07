module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2402_01489.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Optimality Gap Bounds for Conformal Inverse Optimization

This module formalizes the perceived optimality gap (POG) and actual optimality gap (AOG) upper
bounds for conformal inverse optimization, together with formal counterexamples on a smooth
strictly convex ellipse showing why the paper's stated `2(1 - cos(2α₁))` diameter factor fails
for small angles `α₁ ∈ (0, π/6)` and `α₁ = π`.

## Main declarations

* `Papers.arxiv_2402_01489.ForwardProblem.pointwise_pog_le` and
  `Papers.arxiv_2402_01489.ForwardProblem.perceivedOptGap_le`: sharp pointwise and expected
  perceived optimality gap bounds using the exact spherical cap diameter `2 * sin (min α₁ (π / 2))`
  (`prop:pog`), together with `perceivedOptGap_le_cos` recovering the paper's
  `2 - 2 * cos (2 * α₁)` expression on `α₁ ∈ [π / 6, π / 2]`.
* `Papers.arxiv_2402_01489.ForwardProblem.pointwise_aog_le` and
  `Papers.arxiv_2402_01489.ForwardProblem.actualOptGap_le`: sharp pointwise and expected actual
  optimality gap bounds (`prop:aog`), together with `actualOptGap_le_cos` on
  `α₁ ∈ [π / 6, π / 2]`.
* `Papers.arxiv_2402_01489.ForwardProblem.conformalIO_pog_aog_bounds` and
  `Papers.arxiv_2402_01489.ForwardProblem.conformalIO_pog_aog_bounds_cos`: combined POG and AOG
  bounds (`thm:pog`), plus probability-measure variants (`perceivedOptGap_le_of_prob`,
  `actualOptGap_le_of_prob`, `conformalIO_pog_aog_bounds_of_prob`) taking exact
  `μ {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty} = 1` coverage.
* `Papers.arxiv_2402_01489.ellipseProblem`: genuine 2D smooth strictly convex ellipse forward
  optimization instance with `HasBoundedInvFeasSet Set.univ 0` (`η = 0`) and
  `HasBoundedDivergence` (`σ = 0`), yielding strict counterexamples
  `not_thm_pog_literal_small_angle` (`α₁ = arcsin (1 / 5) ∈ (0, π / 6)`) and
  `not_thm_pog_literal_pi` (`α₁ = π`) to the paper's literal `2 - 2 * cos (2 * α₁)` bound, as well
  as the atomless continuous-distribution non-vacuity witness
  `exists_conformalIO_pog_aog_bounds_witness` at `α₁ = π / 4`.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 3.2 (`subsec:prop`): Theorem 3 (`thm:pog`, Eqs. (13)–(14)).
* Appendix B.6 (`sec:proof_pog` / `prop:pog` and `prop:aog`, lines 1406–1708): Propositions 2 and
  3.

## Formalization Notes

* Documented in `README.md#formalization-notes` (Theorem 3 / Propositions 2–3): the proofs in
  Appendix B replace the Euclidean distance `‖θ₁ - θ₂‖₂ ≤ 2 sin α₁` (for `α₁ ≤ π/2`, and
  `≤ 2` for `α₁ > π/2`) on the unit sphere by `2(1 - cos(2α₁)) = 4 sin² α₁`, which is strictly
  smaller than `2 sin α₁` on `(0, π/6)` and vanishes at `α₁ = π`. Formal counterexamples
  `not_thm_pog_literal_small_angle` and `not_thm_pog_literal_pi` prove that the literal
  `(η - 2 cos(2α₁) + 2) μ + η μ_CIO` and `(2 - 2 cos(2α₁) + η + σ) μ* + (η + σ) μ_CIO`
  bounds fail even when every standing and local assumption of Theorem 3 holds with `η = σ = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2402_01489

section Helpers

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

private lemma ForwardProblem.integral_obj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} (hθInt : Integrable θHat μ) (y : X) :
    ∫ ω, P.obj (θHat ω) y ∂μ = P.obj (∫ ω, θHat ω ∂μ) y := by
  have hcoord : ∀ i : Fin d, Integrable (fun ω ↦ θHat ω i) μ :=
    integrable_piLp_iff.mp hθInt
  have hmul : ∀ i : Fin d, Integrable (fun ω ↦ θHat ω i * P.basis i y) μ :=
    fun i ↦ (hcoord i).mul_const (P.basis i y)
  simp_rw [P.obj_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hmul i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, eval_integral_piLp hcoord i]

private lemma nonempty_inter_sphericalCap_ae_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {θBar : EuclideanSpace ℝ (Fin d)} {α₁ : ℝ}
    {u : Ω → U} {xHat : Ω → X}
    (hcov : μ {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty} = 1)
    (hmeas : MeasurableSet {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty}) :
    ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty :=
  (mem_ae_iff_prob_eq_one hmeas).mpr hcov

end Helpers

/-! ### Perceived Optimality Gap Bounds (Proposition 2) -/

section POG

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- Pointwise perceived optimality gap bound at a single sample `(θHat, u)` with `xHat ∈ optSet`
and robust solution `xCIO ∈ robustOptSet (sphericalCap θBar α₁) u`, using the sharp spherical
cap Euclidean diameter `2 * sin (min α₁ (π / 2))`. -/
theorem ForwardProblem.pointwise_pog_le {𝒰 : Set U}
    {θBar θHat : EuclideanSpace ℝ (Fin d)} {α₁ η : ℝ} {u : U} {xHat xCIO : X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : u ∈ 𝒰) (hθHat : ‖θHat‖ = 1)
    (hxHat : xHat ∈ P.optSet θHat u)
    (hxCIO : xCIO ∈ P.robustOptSet (sphericalCap θBar α₁) u)
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hcov : (P.invFeasSet xHat u ∩ sphericalCap θBar α₁).Nonempty) :
    P.obj θHat xCIO - P.obj θHat xHat ≤
      (η + 2 * Real.sin (min α₁ (Real.pi / 2))) * P.lipschitzConst xHat +
        η * P.lipschitzConst xCIO := by
  obtain ⟨θTilde, hθTilde_inv, hθTilde_cap⟩ := hcov
  have hxCIO_feas : xCIO ∈ P.feasible u := (P.mem_robustOptSet_iff.mp hxCIO).1
  have hxHat_feas : xHat ∈ P.feasible u := (P.mem_optSet_iff.mp hxHat).1
  have hθHat_inv : θHat ∈ P.invFeasSet xHat u :=
    (P.mem_invFeasSet_iff).mpr ⟨hxHat, hθHat⟩
  have hdist_inv : ‖θHat - θTilde‖ ≤ η :=
    (P.hasBoundedInvFeasSet_iff 𝒰 η).mp hη u hu xHat hxHat_feas θHat hθHat_inv θTilde hθTilde_inv
  have hlip_CIO : P.obj θHat xCIO - P.obj θTilde xCIO ≤
      P.lipschitzConst xCIO * ‖θHat - θTilde‖ :=
    P.obj_sub_le θHat θTilde xCIO
  have hlip_Hat : P.obj θTilde xHat - P.obj θHat xHat ≤
      P.lipschitzConst xHat * ‖θTilde - θHat‖ :=
    P.obj_sub_le θTilde θHat xHat
  have hnorm_symm : ‖θTilde - θHat‖ = ‖θHat - θTilde‖ := norm_sub_rev θTilde θHat
  have hlip_step : P.obj θHat xCIO - P.obj θHat xHat ≤
      P.obj θTilde xCIO - P.obj θTilde xHat +
        η * (P.lipschitzConst xHat + P.lipschitzConst xCIO) := by
    have hsum_nonneg : 0 ≤ P.lipschitzConst xHat + P.lipschitzConst xCIO :=
      add_nonneg (P.lipschitzConst_nonneg xHat) (P.lipschitzConst_nonneg xCIO)
    have hlip_Hat' : P.obj θTilde xHat - P.obj θHat xHat ≤
        P.lipschitzConst xHat * ‖θHat - θTilde‖ := by
      rwa [← hnorm_symm]
    have h1 : P.obj θHat xCIO - P.obj θHat xHat ≤
        P.obj θTilde xCIO - P.obj θTilde xHat +
          (P.lipschitzConst xHat + P.lipschitzConst xCIO) * ‖θHat - θTilde‖ := by
      have hadd := add_le_add hlip_CIO hlip_Hat'
      linarith
    have h2 : (P.lipschitzConst xHat + P.lipschitzConst xCIO) * ‖θHat - θTilde‖ ≤
        (P.lipschitzConst xHat + P.lipschitzConst xCIO) * η :=
      mul_le_mul_of_nonneg_left hdist_inv hsum_nonneg
    linarith
  have hC_compact : IsCompact (sphericalCap θBar α₁) := isCompact_sphericalCap θBar α₁
  have hC_ne : (sphericalCap θBar α₁).Nonempty := ⟨θTilde, hθTilde_cap⟩
  have hCIO_le_robust : P.obj θTilde xCIO ≤ P.robustObj (sphericalCap θBar α₁) xCIO :=
    P.obj_le_robustObj hC_compact hθTilde_cap
  have hrobust_opt : P.robustObj (sphericalCap θBar α₁) xCIO ≤
      P.robustObj (sphericalCap θBar α₁) xHat :=
    (P.mem_robustOptSet_iff.mp hxCIO).2 xHat hxHat_feas
  obtain ⟨θHatCIO, hθHatCIO_cap, hθHatCIO_eq⟩ :=
    P.exists_mem_eq_robustObj hC_compact hC_ne xHat
  have hlip_cap : P.obj θHatCIO xHat - P.obj θTilde xHat ≤
      P.lipschitzConst xHat * ‖θHatCIO - θTilde‖ :=
    P.obj_sub_le θHatCIO θTilde xHat
  have hdiam : ‖θHatCIO - θTilde‖ ≤ 2 * Real.sin (min α₁ (Real.pi / 2)) :=
    norm_sub_le_two_mul_sin_min_of_mem_sphericalCap hθBar h0 hθHatCIO_cap hθTilde_cap
  have hcap_bound : P.obj θTilde xCIO - P.obj θTilde xHat ≤
      2 * Real.sin (min α₁ (Real.pi / 2)) * P.lipschitzConst xHat := by
    have h_le1 : P.obj θTilde xCIO - P.obj θTilde xHat ≤
        P.obj θHatCIO xHat - P.obj θTilde xHat := by
      linarith
    have h_le2 : P.lipschitzConst xHat * ‖θHatCIO - θTilde‖ ≤
        P.lipschitzConst xHat * (2 * Real.sin (min α₁ (Real.pi / 2))) :=
      mul_le_mul_of_nonneg_left hdiam (P.lipschitzConst_nonneg xHat)
    linarith
  linarith

/-- Expected perceived optimality gap upper bound with sharp spherical cap
diameter `2 * sin (min α₁ (π / 2))`, assuming almost-sure coverage. -/
theorem ForwardProblem.perceivedOptGap_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {𝒰 : Set U} {θBar : EuclideanSpace ℝ (Fin d)} {α₁ η : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO : Ω → X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hIntGap : Integrable (fun ω ↦ P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) μ)
    (hIntHat : Integrable (fun ω ↦ P.lipschitzConst (xHat ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.perceivedOptGap μ θHat xCIO xHat ≤
      (η + 2 * Real.sin (min α₁ (Real.pi / 2))) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
        η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) := by
  set c₁ : ℝ := η + 2 * Real.sin (min α₁ (Real.pi / 2))
  have hae : ∀ᵐ ω ∂μ, P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω) ≤
      c₁ * P.lipschitzConst (xHat ω) + η * P.lipschitzConst (xCIO ω) := by
    filter_upwards [hu, hθHat, hxHat, hxCIO, hcov] with ω huω hθω hxHatω hxCIOω hcovω
    exact P.pointwise_pog_le hθBar h0 huω hθω hxHatω hxCIOω hη hcovω
  have hIntRHS : Integrable
      (fun ω ↦ c₁ * P.lipschitzConst (xHat ω) + η * P.lipschitzConst (xCIO ω)) μ :=
    (hIntHat.const_mul c₁).add (hIntCIO.const_mul η)
  rw [P.perceivedOptGap_def]
  calc
    ∫ ω, (P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) ∂μ
        ≤ ∫ ω, (c₁ * P.lipschitzConst (xHat ω) + η * P.lipschitzConst (xCIO ω)) ∂μ :=
      integral_mono_ae hIntGap hIntRHS hae
    _ = c₁ * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) + η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) := by
      rw [integral_add (hIntHat.const_mul c₁) (hIntCIO.const_mul η),
        integral_const_mul, integral_const_mul]

/-- Expected perceived optimality gap upper bound on a probability space with
unit-probability coverage `μ {ω | ...} = 1`. -/
theorem ForwardProblem.perceivedOptGap_le_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar : EuclideanSpace ℝ (Fin d)} {α₁ η : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO : Ω → X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hcov : μ {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty} = 1)
    (hmeas : MeasurableSet
      {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty})
    (hIntGap : Integrable (fun ω ↦ P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) μ)
    (hIntHat : Integrable (fun ω ↦ P.lipschitzConst (xHat ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.perceivedOptGap μ θHat xCIO xHat ≤
      (η + 2 * Real.sin (min α₁ (Real.pi / 2))) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
        η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) :=
  P.perceivedOptGap_le μ hθBar h0 hu hθHat hxHat hxCIO hη
    (nonempty_inter_sphericalCap_ae_of_prob P μ hcov hmeas) hIntGap hIntHat hIntCIO

/-- Perceived optimality gap bound matching the paper's `η - 2 cos(2 α₁) + 2` expression on the
valid range `α₁ ∈ [π / 6, π / 2]`. -/
theorem ForwardProblem.perceivedOptGap_le_cos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {𝒰 : Set U} {θBar : EuclideanSpace ℝ (Fin d)} {α₁ η : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO : Ω → X}
    (hθBar : ‖θBar‖ = 1) (hα₁_lo : Real.pi / 6 ≤ α₁) (hα₁_hi : α₁ ≤ Real.pi / 2)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hIntGap : Integrable (fun ω ↦ P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) μ)
    (hIntHat : Integrable (fun ω ↦ P.lipschitzConst (xHat ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.perceivedOptGap μ θHat xCIO xHat ≤
      (η - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
        η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) := by
  have h0 : 0 ≤ α₁ := by linarith [Real.pi_pos]
  have hsharp := P.perceivedOptGap_le μ hθBar h0 hu hθHat hxHat hxCIO hη hcov hIntGap hIntHat
    hIntCIO
  rw [min_eq_left hα₁_hi] at hsharp
  have htrig : 2 * Real.sin α₁ ≤ 2 - 2 * Real.cos (2 * α₁) :=
    two_mul_sin_le_two_sub_two_mul_cos_two_mul hα₁_lo hα₁_hi
  have hμHat_nonneg : 0 ≤ ∫ ω, P.lipschitzConst (xHat ω) ∂μ :=
    integral_nonneg fun ω ↦ P.lipschitzConst_nonneg (xHat ω)
  have hmul : (η + 2 * Real.sin α₁) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) ≤
      (η - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) :=
    mul_le_mul_of_nonneg_right (by linarith) hμHat_nonneg
  linarith

end POG

/-! ### Actual Optimality Gap Bounds (Proposition 3) and Combined Theorem 3 -/

section AOG

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

private lemma ForwardProblem.obj_sub_le_of_near_sphericalCap
    {θBar θ : EuclideanSpace ℝ (Fin d)} {α₁ η : ℝ} {u₀ : U} {xStar₀ xCIO₀ : X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hxStar₀ : xStar₀ ∈ P.feasible u₀)
    (hxCIO₀ : xCIO₀ ∈ P.robustOptSet (sphericalCap θBar α₁) u₀)
    (hnear : ∃ θTilde ∈ sphericalCap θBar α₁, ‖θ - θTilde‖ ≤ η) :
    P.obj θ xCIO₀ - P.obj θ xStar₀ ≤
      (2 * Real.sin (min α₁ (Real.pi / 2)) + η) * P.lipschitzConst xStar₀ +
        η * P.lipschitzConst xCIO₀ := by
  obtain ⟨θTilde, hθTilde_cap, hdist⟩ := hnear
  have hlip_CIO : P.obj θ xCIO₀ - P.obj θTilde xCIO₀ ≤ P.lipschitzConst xCIO₀ * ‖θ - θTilde‖ :=
    P.obj_sub_le θ θTilde xCIO₀
  have hlip_Star : P.obj θTilde xStar₀ - P.obj θ xStar₀ ≤
      P.lipschitzConst xStar₀ * ‖θTilde - θ‖ :=
    P.obj_sub_le θTilde θ xStar₀
  have hnorm_symm : ‖θTilde - θ‖ = ‖θ - θTilde‖ := norm_sub_rev θTilde θ
  have hsum_nonneg : 0 ≤ P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀ :=
    add_nonneg (P.lipschitzConst_nonneg xStar₀) (P.lipschitzConst_nonneg xCIO₀)
  have hlip_step : P.obj θ xCIO₀ - P.obj θ xStar₀ ≤
      P.obj θTilde xCIO₀ - P.obj θTilde xStar₀ +
        η * (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) := by
    have hlip_Star' : P.obj θTilde xStar₀ - P.obj θ xStar₀ ≤
        P.lipschitzConst xStar₀ * ‖θ - θTilde‖ := by
      rwa [← hnorm_symm]
    have h1 : P.obj θ xCIO₀ - P.obj θ xStar₀ ≤
        P.obj θTilde xCIO₀ - P.obj θTilde xStar₀ +
          (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) * ‖θ - θTilde‖ := by
      have hadd := add_le_add hlip_CIO hlip_Star'
      linarith
    have h2 : (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) * ‖θ - θTilde‖ ≤
        (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) * η :=
      mul_le_mul_of_nonneg_left hdist hsum_nonneg
    linarith
  have hC_compact : IsCompact (sphericalCap θBar α₁) := isCompact_sphericalCap θBar α₁
  have hC_ne : (sphericalCap θBar α₁).Nonempty := ⟨θTilde, hθTilde_cap⟩
  have hCIO_le_robust : P.obj θTilde xCIO₀ ≤ P.robustObj (sphericalCap θBar α₁) xCIO₀ :=
    P.obj_le_robustObj hC_compact hθTilde_cap
  have hrobust_opt : P.robustObj (sphericalCap θBar α₁) xCIO₀ ≤
      P.robustObj (sphericalCap θBar α₁) xStar₀ :=
    (P.mem_robustOptSet_iff.mp hxCIO₀).2 xStar₀ hxStar₀
  obtain ⟨θStarCIO, hθStarCIO_cap, hθStarCIO_eq⟩ :=
    P.exists_mem_eq_robustObj hC_compact hC_ne xStar₀
  have hlip_cap : P.obj θStarCIO xStar₀ - P.obj θTilde xStar₀ ≤
      P.lipschitzConst xStar₀ * ‖θStarCIO - θTilde‖ :=
    P.obj_sub_le θStarCIO θTilde xStar₀
  have hdiam : ‖θStarCIO - θTilde‖ ≤ 2 * Real.sin (min α₁ (Real.pi / 2)) :=
    norm_sub_le_two_mul_sin_min_of_mem_sphericalCap hθBar h0 hθStarCIO_cap hθTilde_cap
  have hcap_bound : P.obj θTilde xCIO₀ - P.obj θTilde xStar₀ ≤
      2 * Real.sin (min α₁ (Real.pi / 2)) * P.lipschitzConst xStar₀ := by
    have h1 : P.obj θTilde xCIO₀ - P.obj θTilde xStar₀ ≤
        P.obj θStarCIO xStar₀ - P.obj θTilde xStar₀ := by
      linarith
    have h2 : P.lipschitzConst xStar₀ * ‖θStarCIO - θTilde‖ ≤
        P.lipschitzConst xStar₀ * (2 * Real.sin (min α₁ (Real.pi / 2))) :=
      mul_le_mul_of_nonneg_left hdiam (P.lipschitzConst_nonneg xStar₀)
    linarith
  linarith

/-- Pointwise actual optimality gap bound for a fixed decision `xCIO₀ ∈ robustOptSet` and feasible
decision `xStar₀ ∈ feasible u₀`, assuming `HasBoundedDivergence μ θHat θStar σ`,
`HasBoundedInvFeasSet 𝒰 η`, and almost-sure spherical cap coverage for `(θHat, xHat, u)`. -/
theorem ForwardProblem.pointwise_aog_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat : Ω → X}
    {u₀ : U} {xStar₀ xCIO₀ : X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hxStar₀ : xStar₀ ∈ P.feasible u₀)
    (hxCIO₀ : xCIO₀ ∈ P.robustOptSet (sphericalCap θBar α₁) u₀)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hθInt : Integrable θHat μ) :
    P.obj θStar xCIO₀ - P.obj θStar xStar₀ ≤
      (2 * Real.sin (min α₁ (Real.pi / 2)) + η + σ) * P.lipschitzConst xStar₀ +
        (η + σ) * P.lipschitzConst xCIO₀ := by
  have hnear_ae : ∀ᵐ ω ∂μ, ∃ θTilde ∈ sphericalCap θBar α₁, ‖θHat ω - θTilde‖ ≤ η := by
    filter_upwards [hu, hθHat, hxHat, hcov] with ω huω hθω hxHatω hcovω
    obtain ⟨θTilde, hθTilde_inv, hθTilde_cap⟩ := hcovω
    have hxHat_feas : xHat ω ∈ P.feasible (u ω) := (P.mem_optSet_iff.mp hxHatω).1
    have hθHat_inv : θHat ω ∈ P.invFeasSet (xHat ω) (u ω) :=
      (P.mem_invFeasSet_iff).mpr ⟨hxHatω, hθω⟩
    exact ⟨θTilde, hθTilde_cap, (P.hasBoundedInvFeasSet_iff 𝒰 η).mp hη (u ω) huω (xHat ω)
      hxHat_feas (θHat ω) hθHat_inv θTilde hθTilde_inv⟩
  set rhs : ℝ := (2 * Real.sin (min α₁ (Real.pi / 2)) + η) * P.lipschitzConst xStar₀ +
    η * P.lipschitzConst xCIO₀
  have hae_bound : ∀ᵐ ω ∂μ, P.obj (θHat ω) xCIO₀ - P.obj (θHat ω) xStar₀ ≤ rhs := by
    filter_upwards [hnear_ae] with ω hnearω
    exact P.obj_sub_le_of_near_sphericalCap hθBar h0 hxStar₀ hxCIO₀ hnearω
  have hobjInt : ∀ y : X, Integrable (fun ω ↦ P.obj (θHat ω) y) μ := by
    intro y
    have hcoord : ∀ i : Fin d, Integrable (fun ω ↦ θHat ω i) μ :=
      integrable_piLp_iff.mp hθInt
    simp_rw [P.obj_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).mul_const (P.basis i y)
  have hgapInt : Integrable (fun ω ↦ P.obj (θHat ω) xCIO₀ - P.obj (θHat ω) xStar₀) μ :=
    (hobjInt xCIO₀).sub (hobjInt xStar₀)
  have hmean_bound : P.obj (∫ ω, θHat ω ∂μ) xCIO₀ - P.obj (∫ ω, θHat ω ∂μ) xStar₀ ≤ rhs := by
    rw [← P.integral_obj μ hθInt xCIO₀, ← P.integral_obj μ hθInt xStar₀,
      ← integral_sub (hobjInt xCIO₀) (hobjInt xStar₀)]
    calc
      ∫ ω, (P.obj (θHat ω) xCIO₀ - P.obj (θHat ω) xStar₀) ∂μ ≤ ∫ _, rhs ∂μ :=
        integral_mono_ae hgapInt (integrable_const rhs) hae_bound
      _ = rhs := by simp
  have hdiv : ‖θStar - ∫ ω, θHat ω ∂μ‖ ≤ σ := by
    rw [norm_sub_rev]
    exact (hasBoundedDivergence_iff μ θHat θStar σ).mp hσ
  have hlip_CIO : P.obj θStar xCIO₀ - P.obj (∫ ω, θHat ω ∂μ) xCIO₀ ≤
      P.lipschitzConst xCIO₀ * ‖θStar - ∫ ω, θHat ω ∂μ‖ :=
    P.obj_sub_le θStar (∫ ω, θHat ω ∂μ) xCIO₀
  have hlip_Star : P.obj (∫ ω, θHat ω ∂μ) xStar₀ - P.obj θStar xStar₀ ≤
      P.lipschitzConst xStar₀ * ‖(∫ ω, θHat ω ∂μ) - θStar‖ :=
    P.obj_sub_le (∫ ω, θHat ω ∂μ) θStar xStar₀
  have hnorm_rev : ‖(∫ ω, θHat ω ∂μ) - θStar‖ = ‖θStar - ∫ ω, θHat ω ∂μ‖ :=
    norm_sub_rev _ _
  have hsum_nonneg : 0 ≤ P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀ :=
    add_nonneg (P.lipschitzConst_nonneg xStar₀) (P.lipschitzConst_nonneg xCIO₀)
  have hdiv_step : P.obj θStar xCIO₀ - P.obj θStar xStar₀ ≤
      P.obj (∫ ω, θHat ω ∂μ) xCIO₀ - P.obj (∫ ω, θHat ω ∂μ) xStar₀ +
        σ * (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) := by
    have hlip_Star' : P.obj (∫ ω, θHat ω ∂μ) xStar₀ - P.obj θStar xStar₀ ≤
        P.lipschitzConst xStar₀ * ‖θStar - ∫ ω, θHat ω ∂μ‖ := by
      rwa [← hnorm_rev]
    have h1 : P.obj θStar xCIO₀ - P.obj θStar xStar₀ ≤
        P.obj (∫ ω, θHat ω ∂μ) xCIO₀ - P.obj (∫ ω, θHat ω ∂μ) xStar₀ +
          (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) * ‖θStar - ∫ ω, θHat ω ∂μ‖ := by
      have hadd := add_le_add hlip_CIO hlip_Star'
      linarith
    have h2 : (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) * ‖θStar - ∫ ω, θHat ω ∂μ‖ ≤
        (P.lipschitzConst xStar₀ + P.lipschitzConst xCIO₀) * σ :=
      mul_le_mul_of_nonneg_left hdiv hsum_nonneg
    linarith
  linarith

/-- Expected actual optimality gap upper bound with sharp spherical cap
diameter `2 * sin (min α₁ (π / 2))`, assuming almost-sure coverage. -/
theorem ForwardProblem.actualOptGap_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO xOptStar : Ω → X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hxStar : ∀ᵐ ω ∂μ, xOptStar ω ∈ P.feasible (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hθInt : Integrable θHat μ)
    (hIntGap : Integrable (fun ω ↦ P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) μ)
    (hIntStar : Integrable (fun ω ↦ P.lipschitzConst (xOptStar ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.actualOptGap μ θStar xCIO xOptStar ≤
      (2 * Real.sin (min α₁ (Real.pi / 2)) + η + σ) *
          (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
        (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) := by
  set c₁ : ℝ := 2 * Real.sin (min α₁ (Real.pi / 2)) + η + σ
  have hae : ∀ᵐ ω ∂μ, P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω) ≤
      c₁ * P.lipschitzConst (xOptStar ω) + (η + σ) * P.lipschitzConst (xCIO ω) := by
    filter_upwards [hxStar, hxCIO] with ω hxStarω hxCIOω
    exact P.pointwise_aog_le μ hθBar h0 hxStarω hxCIOω hu hθHat hxHat hη hσ hcov hθInt
  have hIntRHS : Integrable
      (fun ω ↦ c₁ * P.lipschitzConst (xOptStar ω) + (η + σ) * P.lipschitzConst (xCIO ω)) μ :=
    (hIntStar.const_mul c₁).add (hIntCIO.const_mul (η + σ))
  rw [P.actualOptGap_def]
  calc
    ∫ ω, (P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) ∂μ
        ≤ ∫ ω,
            (c₁ * P.lipschitzConst (xOptStar ω) + (η + σ) * P.lipschitzConst (xCIO ω)) ∂μ :=
      integral_mono_ae hIntGap hIntRHS hae
    _ = c₁ * (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
          (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) := by
      rw [integral_add (hIntStar.const_mul c₁) (hIntCIO.const_mul (η + σ)),
        integral_const_mul, integral_const_mul]

/-- Expected actual optimality gap upper bound on a probability space with
unit-probability coverage `μ {ω | ...} = 1`. -/
theorem ForwardProblem.actualOptGap_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO xOptStar : Ω → X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hxStar : ∀ᵐ ω ∂μ, xOptStar ω ∈ P.feasible (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : μ {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty} = 1)
    (hmeas : MeasurableSet
      {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty})
    (hθInt : Integrable θHat μ)
    (hIntGap : Integrable (fun ω ↦ P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) μ)
    (hIntStar : Integrable (fun ω ↦ P.lipschitzConst (xOptStar ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.actualOptGap μ θStar xCIO xOptStar ≤
      (2 * Real.sin (min α₁ (Real.pi / 2)) + η + σ) *
          (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
        (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) :=
  P.actualOptGap_le μ hθBar h0 hu hθHat hxHat hxCIO hxStar hη hσ
    (nonempty_inter_sphericalCap_ae_of_prob P μ hcov hmeas) hθInt hIntGap hIntStar hIntCIO

/-- Actual optimality gap bound matching the paper's `2 - 2 cos(2 α₁) + η + σ` expression on
the valid range `α₁ ∈ [π / 6, π / 2]`. -/
theorem ForwardProblem.actualOptGap_le_cos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO xOptStar : Ω → X}
    (hθBar : ‖θBar‖ = 1) (hα₁_lo : Real.pi / 6 ≤ α₁) (hα₁_hi : α₁ ≤ Real.pi / 2)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hxStar : ∀ᵐ ω ∂μ, xOptStar ω ∈ P.feasible (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hθInt : Integrable θHat μ)
    (hIntGap : Integrable (fun ω ↦ P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) μ)
    (hIntStar : Integrable (fun ω ↦ P.lipschitzConst (xOptStar ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.actualOptGap μ θStar xCIO xOptStar ≤
      (2 - 2 * Real.cos (2 * α₁) + η + σ) * (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
        (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) := by
  have h0 : 0 ≤ α₁ := by linarith [Real.pi_pos]
  have hsharp := P.actualOptGap_le μ hθBar h0 hu hθHat hxHat hxCIO hxStar hη hσ hcov hθInt
    hIntGap hIntStar hIntCIO
  rw [min_eq_left hα₁_hi] at hsharp
  have htrig : 2 * Real.sin α₁ ≤ 2 - 2 * Real.cos (2 * α₁) :=
    two_mul_sin_le_two_sub_two_mul_cos_two_mul hα₁_lo hα₁_hi
  have hμStar_nonneg : 0 ≤ ∫ ω, P.lipschitzConst (xOptStar ω) ∂μ :=
    integral_nonneg fun ω ↦ P.lipschitzConst_nonneg (xOptStar ω)
  have hmul : (2 * Real.sin α₁ + η + σ) * (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) ≤
      (2 - 2 * Real.cos (2 * α₁) + η + σ) * (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) :=
    mul_le_mul_of_nonneg_right (by linarith) hμStar_nonneg
  linarith

/-- Combined POG and AOG bounds for conformal inverse optimization (sharp form with
`2 * sin (min α₁ (π / 2))` valid for all `α₁ ≥ 0`). -/
theorem ForwardProblem.conformalIO_pog_aog_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO xOptStar : Ω → X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hxStar : ∀ᵐ ω ∂μ, xOptStar ω ∈ P.feasible (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hθInt : Integrable θHat μ)
    (hIntPOG : Integrable (fun ω ↦ P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) μ)
    (hIntAOG : Integrable (fun ω ↦ P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) μ)
    (hIntHat : Integrable (fun ω ↦ P.lipschitzConst (xHat ω)) μ)
    (hIntStar : Integrable (fun ω ↦ P.lipschitzConst (xOptStar ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.perceivedOptGap μ θHat xCIO xHat ≤
        (η + 2 * Real.sin (min α₁ (Real.pi / 2))) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) ∧
      P.actualOptGap μ θStar xCIO xOptStar ≤
        (2 * Real.sin (min α₁ (Real.pi / 2)) + η + σ) *
            (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
          (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) :=
  ⟨P.perceivedOptGap_le μ hθBar h0 hu hθHat hxHat hxCIO hη hcov hIntPOG hIntHat hIntCIO,
    P.actualOptGap_le μ hθBar h0 hu hθHat hxHat hxCIO hxStar hη hσ hcov hθInt hIntAOG hIntStar
      hIntCIO⟩

/-- Combined POG and AOG bounds on a probability space with unit-probability coverage
`μ {ω | ...} = 1`. -/
theorem ForwardProblem.conformalIO_pog_aog_bounds_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO xOptStar : Ω → X}
    (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α₁)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hxStar : ∀ᵐ ω ∂μ, xOptStar ω ∈ P.feasible (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : μ {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty} = 1)
    (hmeas : MeasurableSet
      {ω | (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty})
    (hθInt : Integrable θHat μ)
    (hIntPOG : Integrable (fun ω ↦ P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) μ)
    (hIntAOG : Integrable (fun ω ↦ P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) μ)
    (hIntHat : Integrable (fun ω ↦ P.lipschitzConst (xHat ω)) μ)
    (hIntStar : Integrable (fun ω ↦ P.lipschitzConst (xOptStar ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.perceivedOptGap μ θHat xCIO xHat ≤
        (η + 2 * Real.sin (min α₁ (Real.pi / 2))) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) ∧
      P.actualOptGap μ θStar xCIO xOptStar ≤
        (2 * Real.sin (min α₁ (Real.pi / 2)) + η + σ) *
            (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
          (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) :=
  P.conformalIO_pog_aog_bounds μ hθBar h0 hu hθHat hxHat hxCIO hxStar hη hσ
    (nonempty_inter_sphericalCap_ae_of_prob P μ hcov hmeas) hθInt hIntPOG hIntAOG hIntHat hIntStar
    hIntCIO

/-- Combined POG and AOG bounds matching the paper's `2 - 2 cos(2 α₁)` formulation on
`α₁ ∈ [π / 6, π / 2]`. -/
theorem ForwardProblem.conformalIO_pog_aog_bounds_cos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒰 : Set U} {θBar θStar : EuclideanSpace ℝ (Fin d)} {α₁ η σ : ℝ}
    {θHat : Ω → EuclideanSpace ℝ (Fin d)} {u : Ω → U} {xHat xCIO xOptStar : Ω → X}
    (hθBar : ‖θBar‖ = 1) (hα₁_lo : Real.pi / 6 ≤ α₁) (hα₁_hi : α₁ ≤ Real.pi / 2)
    (hu : ∀ᵐ ω ∂μ, u ω ∈ 𝒰)
    (hθHat : ∀ᵐ ω ∂μ, ‖θHat ω‖ = 1)
    (hxHat : ∀ᵐ ω ∂μ, xHat ω ∈ P.optSet (θHat ω) (u ω))
    (hxCIO : ∀ᵐ ω ∂μ, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω))
    (hxStar : ∀ᵐ ω ∂μ, xOptStar ω ∈ P.feasible (u ω))
    (hη : P.HasBoundedInvFeasSet 𝒰 η)
    (hσ : HasBoundedDivergence μ θHat θStar σ)
    (hcov : ∀ᵐ ω ∂μ, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty)
    (hθInt : Integrable θHat μ)
    (hIntPOG : Integrable (fun ω ↦ P.obj (θHat ω) (xCIO ω) - P.obj (θHat ω) (xHat ω)) μ)
    (hIntAOG : Integrable (fun ω ↦ P.obj θStar (xCIO ω) - P.obj θStar (xOptStar ω)) μ)
    (hIntHat : Integrable (fun ω ↦ P.lipschitzConst (xHat ω)) μ)
    (hIntStar : Integrable (fun ω ↦ P.lipschitzConst (xOptStar ω)) μ)
    (hIntCIO : Integrable (fun ω ↦ P.lipschitzConst (xCIO ω)) μ) :
    P.perceivedOptGap μ θHat xCIO xHat ≤
        (η - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          η * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) ∧
      P.actualOptGap μ θStar xCIO xOptStar ≤
        (2 - 2 * Real.cos (2 * α₁) + η + σ) * (∫ ω, P.lipschitzConst (xOptStar ω) ∂μ) +
          (η + σ) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) :=
  ⟨P.perceivedOptGap_le_cos μ hθBar hα₁_lo hα₁_hi hu hθHat hxHat hxCIO hη hcov hIntPOG hIntHat
      hIntCIO,
    P.actualOptGap_le_cos μ hθBar hα₁_lo hα₁_hi hu hθHat hxHat hxCIO hxStar hη hσ hcov hθInt
      hIntAOG hIntStar hIntCIO⟩

end AOG

/-! ### Formal Counterexamples to the Literal `2(1 - cos(2α₁))` Diameter Bound -/

section Counterexamples

/-- A 2-dimensional linear forward optimization problem over the strictly convex ellipse
`{x ∈ ℝ² | ((x 0 - ε) / ε)² + (x 1)² ≤ 1}` (for `ε > 0`, e.g., `ε = 1/100` or `ε = 1`). -/
def ellipseProblem (ε : ℝ) : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit where
  basis i x := x i
  feasible _ := {x | ((x 0 - ε) / ε) ^ 2 + (x 1) ^ 2 ≤ 1}

lemma ellipseProblem_obj (ε : ℝ) (θ x : EuclideanSpace ℝ (Fin 2)) :
    (ellipseProblem ε).obj θ x = θ 0 * x 0 + θ 1 * x 1 := by
  rw [ForwardProblem.obj_def, Fin.sum_univ_two]
  rfl

lemma ellipseProblem_lipschitzConst (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (ellipseProblem ε).lipschitzConst x = ‖x‖ := by
  rw [ForwardProblem.lipschitzConst_eq_norm]
  congr 1

private lemma mem_ellipseProblem_feasible_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (ellipseProblem ε).feasible () ↔ ((x 0 - ε) / ε) ^ 2 + (x 1) ^ 2 ≤ 1 :=
  Iff.rfl

private lemma ellipseProblem_zero_mem {ε : ℝ} (hε : ε ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (ellipseProblem ε).feasible () := by
  rw [mem_ellipseProblem_feasible_iff]
  simp [hε]

private lemma ellipseProblem_x0_nonneg {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ellipseProblem ε).feasible ()) : 0 ≤ x 0 := by
  rw [mem_ellipseProblem_feasible_iff] at hx
  have hsq : ((x 0 - ε) / ε) ^ 2 ≤ 1 := by linarith [sq_nonneg (x 1)]
  have habs : |(x 0 - ε) / ε| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hsq
  have hle : -1 ≤ (x 0 - ε) / ε := (abs_le.mp habs).1
  rw [le_div_iff₀ hε] at hle
  linarith

private lemma ellipseProblem_norm_sq_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have h := congrArg (fun t : ℝ ↦ t ^ 2) hx
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma norm_toLp_two_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
  have h1 : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
  rw [h0, h1]
  simp [Real.norm_eq_abs, sq_abs, hab]

private lemma mem_sphericalCap_e1 {a b α₁ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hcos : Real.cos α₁ ≤ a) :
    WithLp.toLp 2 ![a, b] ∈ sphericalCap (WithLp.toLp 2 ![1, 0]) α₁ := by
  refine ⟨norm_toLp_two_eq_one hab, ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
  have e0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
  have e1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  simpa [h0, e0, e1] using hcos

private lemma ellipseProblem_r_pos {ε a b : ℝ} (hε : 0 < ε) (hab : a ^ 2 + b ^ 2 = 1) :
    0 < √((ε * a) ^ 2 + b ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  by_cases ha : a = 0
  · have hb : b ^ 2 = 1 := by nlinarith [ha, hab]
    nlinarith [sq_nonneg (ε * a)]
  · have h1 : 0 < (ε * a) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hε.ne' ha)
    linarith [sq_nonneg b]

private lemma ellipseProblem_unique_invFeasSet {ε : ℝ} (hε : 0 < ε) :
    (ellipseProblem ε).HasBoundedInvFeasSet Set.univ 0 := by
  rw [ForwardProblem.hasBoundedInvFeasSet_iff]
  rintro ⟨⟩ _ x hx θ hθ θ' hθ'
  have hθ_opt : x ∈ (ellipseProblem ε).optSet θ () :=
    ((ellipseProblem ε).mem_invFeasSet_iff.mp hθ).1
  have hθ_norm : ‖θ‖ = 1 := ((ellipseProblem ε).mem_invFeasSet_iff.mp hθ).2
  have hθ'_opt : x ∈ (ellipseProblem ε).optSet θ' () :=
    ((ellipseProblem ε).mem_invFeasSet_iff.mp hθ').1
  have hθ'_norm : ‖θ'‖ = 1 := ((ellipseProblem ε).mem_invFeasSet_iff.mp hθ').2
  have h_uniq : ∀ {ϑ : EuclideanSpace ℝ (Fin 2)},
      x ∈ (ellipseProblem ε).optSet ϑ () → ‖ϑ‖ = 1 →
      (x 0 - ε) / ε = -(ε * ϑ 0) / √((ε * ϑ 0) ^ 2 + ϑ 1 ^ 2) ∧
        x 1 = -ϑ 1 / √((ε * ϑ 0) ^ 2 + ϑ 1 ^ 2) := by
    intro ϑ hϑ_opt hϑ_norm
    set w₀ : ℝ := ε * ϑ 0
    set w₁ : ℝ := ϑ 1
    set r : ℝ := √(w₀ ^ 2 + w₁ ^ 2)
    have hϑ_sq : ϑ 0 ^ 2 + ϑ 1 ^ 2 = 1 := ellipseProblem_norm_sq_eq_one hϑ_norm
    have hr_pos : 0 < r := ellipseProblem_r_pos hε hϑ_sq
    set y : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![ε - ε * (w₀ / r), -w₁ / r]
    have hy0 : y 0 = ε - ε * (w₀ / r) := rfl
    have hy1 : y 1 = -w₁ / r := rfl
    have hr_sq : r ^ 2 = w₀ ^ 2 + w₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hy_feas : y ∈ (ellipseProblem ε).feasible () := by
      rw [mem_ellipseProblem_feasible_iff, hy0, hy1]
      have hdiv : ((ε - ε * (w₀ / r) - ε) / ε) ^ 2 + (-w₁ / r) ^ 2 =
          (w₀ ^ 2 + w₁ ^ 2) / r ^ 2 := by
        field_simp [hε.ne', hr_pos.ne']
        ring
      rw [hdiv, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
    have hle_y : (ellipseProblem ε).obj ϑ x ≤ (ellipseProblem ε).obj ϑ y :=
      ((ellipseProblem ε).mem_optSet_iff.mp hϑ_opt).2 y hy_feas
    have hx_feas := ((ellipseProblem ε).mem_optSet_iff.mp hϑ_opt).1
    rw [mem_ellipseProblem_feasible_iff] at hx_feas
    set u₀ : ℝ := (x 0 - ε) / ε
    set u₁ : ℝ := x 1
    have hu_sq : u₀ ^ 2 + u₁ ^ 2 ≤ 1 := hx_feas
    have hx0_eq : x 0 = ε + ε * u₀ := by
      simp only [u₀]
      field_simp [hε.ne']
      ring
    have hobj_x : (ellipseProblem ε).obj ϑ x = ε * ϑ 0 + (w₀ * u₀ + w₁ * u₁) := by
      rw [ellipseProblem_obj, hx0_eq]
      simp only [w₀, w₁, u₁]
      ring
    have hobj_y : (ellipseProblem ε).obj ϑ y = ε * ϑ 0 - r := by
      rw [ellipseProblem_obj, hy0, hy1]
      have hcalc : ϑ 0 * (ε - ε * (w₀ / r)) + ϑ 1 * (-w₁ / r) =
          ε * ϑ 0 - (w₀ ^ 2 + w₁ ^ 2) / r := by
        simp only [w₀, w₁]
        field_simp [hr_pos.ne']
        ring
      rw [hcalc, ← hr_sq, sq, mul_div_cancel_right₀ r hr_pos.ne']
    have hdot_le : w₀ * u₀ + w₁ * u₁ ≤ -r := by linarith
    have hdiff_sq : (u₀ + w₀ / r) ^ 2 + (u₁ + w₁ / r) ^ 2 =
        u₀ ^ 2 + u₁ ^ 2 + 2 / r * (w₀ * u₀ + w₁ * u₁) + (w₀ ^ 2 + w₁ ^ 2) / r ^ 2 := by
      field_simp [hr_pos.ne']
      ring
    have hdiff_nonpos : (u₀ + w₀ / r) ^ 2 + (u₁ + w₁ / r) ^ 2 ≤ 0 := by
      rw [hdiff_sq, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
      have hterm : 2 / r * (w₀ * u₀ + w₁ * u₁) ≤ -2 := by
        have h1 : 2 / r * (w₀ * u₀ + w₁ * u₁) ≤ 2 / r * (-r) :=
          mul_le_mul_of_nonneg_left hdot_le (by positivity)
        have h2 : 2 / r * (-r) = -2 := by field_simp [hr_pos.ne']
        linarith
      linarith
    have hu0_eq : u₀ + w₀ / r = 0 := by
      nlinarith [sq_nonneg (u₀ + w₀ / r), sq_nonneg (u₁ + w₁ / r)]
    have hu1_eq : u₁ + w₁ / r = 0 := by
      nlinarith [sq_nonneg (u₀ + w₀ / r), sq_nonneg (u₁ + w₁ / r)]
    constructor
    · change u₀ = -w₀ / r
      linarith [show -w₀ / r = -(w₀ / r) by ring]
    · change u₁ = -w₁ / r
      linarith [show -w₁ / r = -(w₁ / r) by ring]
  obtain ⟨h0_θ, h1_θ⟩ := h_uniq hθ_opt hθ_norm
  obtain ⟨h0_θ', h1_θ'⟩ := h_uniq hθ'_opt hθ'_norm
  set r : ℝ := √((ε * θ 0) ^ 2 + θ 1 ^ 2)
  set r' : ℝ := √((ε * θ' 0) ^ 2 + θ' 1 ^ 2)
  have hθ_sq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := ellipseProblem_norm_sq_eq_one hθ_norm
  have hθ'_sq : θ' 0 ^ 2 + θ' 1 ^ 2 = 1 := ellipseProblem_norm_sq_eq_one hθ'_norm
  have hr_pos : 0 < r := ellipseProblem_r_pos hε hθ_sq
  have hr'_pos : 0 < r' := ellipseProblem_r_pos hε hθ'_sq
  have hr_ratio0 : ε * θ 0 / r = ε * θ' 0 / r' := by
    have hneg : -(ε * θ 0) / r = -(ε * θ' 0) / r' := h0_θ.symm.trans h0_θ'
    have hneg' := congrArg Neg.neg hneg
    simpa [neg_div] using hneg'
  have hr_ratio1 : θ 1 / r = θ' 1 / r' := by
    have hneg : -θ 1 / r = -θ' 1 / r' := h1_θ.symm.trans h1_θ'
    have hneg' := congrArg Neg.neg hneg
    simpa [neg_div] using hneg'
  have hprop0 : θ 0 = (r / r') * θ' 0 := by
    have hmul : (ε * θ 0) * r' = (ε * θ' 0) * r :=
      (div_eq_div_iff hr_pos.ne' hr'_pos.ne').mp hr_ratio0
    have hmul' : ε * (θ 0 * r') = ε * ((r / r') * θ' 0 * r') := by
      calc
        ε * (θ 0 * r') = (ε * θ 0) * r' := by ring
        _ = (ε * θ' 0) * r := hmul
        _ = ε * ((r / r') * θ' 0 * r') := by field_simp [hr'_pos.ne']
    have h1 := mul_left_cancel₀ hε.ne' hmul'
    exact mul_right_cancel₀ hr'_pos.ne' h1
  have hprop1 : θ 1 = (r / r') * θ' 1 := by
    have hmul : θ 1 * r' = θ' 1 * r := (div_eq_div_iff hr_pos.ne' hr'_pos.ne').mp hr_ratio1
    have hmul' : θ 1 * r' = (r / r') * θ' 1 * r' := by
      calc
        θ 1 * r' = θ' 1 * r := hmul
        _ = (r / r') * θ' 1 * r' := by field_simp [hr'_pos.ne']
    exact mul_right_cancel₀ hr'_pos.ne' hmul'
  have hc_sq : (r / r') ^ 2 = 1 := by
    have hsub : ((r / r') * θ' 0) ^ 2 + ((r / r') * θ' 1) ^ 2 = 1 := by
      rw [← hprop0, ← hprop1]
      exact hθ_sq
    calc
      (r / r') ^ 2 = (r / r') ^ 2 * (θ' 0 ^ 2 + θ' 1 ^ 2) := by rw [hθ'_sq, mul_one]
      _ = ((r / r') * θ' 0) ^ 2 + ((r / r') * θ' 1) ^ 2 := by ring
      _ = 1 := hsub
  have hc_eq : r / r' = 1 := by
    have hc_pos : 0 < r / r' := div_pos hr_pos hr'_pos
    rcases sq_eq_one_iff.mp hc_sq with h | h
    · exact h
    · linarith
  have hθ_eq : θ = θ' := by
    ext i
    fin_cases i
    · simpa [hc_eq] using hprop0
    · simpa [hc_eq] using hprop1
  simp [hθ_eq]

private lemma ellipseProblem_opt_at_angle {ε : ℝ} (α₁ : ℝ) (hε : 0 < ε) :
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α₁, Real.sin α₁]
    let xHat : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![ε - ε ^ 2 * Real.cos α₁ / √(ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2),
        -Real.sin α₁ / √(ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2)]
    ‖θStar‖ = 1 ∧
      xHat ∈ (ellipseProblem ε).optSet θStar () ∧
      (ellipseProblem ε).obj θStar xHat =
        ε * Real.cos α₁ - √(ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) := by
  set θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α₁, Real.sin α₁]
  set r : ℝ := √(ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2)
  set xHat : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![ε - ε ^ 2 * Real.cos α₁ / r, -Real.sin α₁ / r]
  have hr_pos : 0 < r := by
    have hpos : 0 < √((ε * Real.cos α₁) ^ 2 + Real.sin α₁ ^ 2) :=
      ellipseProblem_r_pos hε (Real.cos_sq_add_sin_sq α₁)
    simpa [r, mul_pow] using hpos
  have hr_sq : r ^ 2 = ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hθStar_norm : ‖θStar‖ = 1 := norm_toLp_two_eq_one (Real.cos_sq_add_sin_sq α₁)
  have hxHat_feas : xHat ∈ (ellipseProblem ε).feasible () := by
    rw [mem_ellipseProblem_feasible_iff]
    have hx0 : xHat 0 = ε - ε ^ 2 * Real.cos α₁ / r := rfl
    have hx1 : xHat 1 = -Real.sin α₁ / r := rfl
    rw [hx0, hx1]
    have hcalc : ((ε - ε ^ 2 * Real.cos α₁ / r - ε) / ε) ^ 2 + (-Real.sin α₁ / r) ^ 2 =
        (ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) / r ^ 2 := by
      field_simp [hε.ne', hr_pos.ne']
      ring
    rw [hcalc, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  have hxHat_obj : (ellipseProblem ε).obj θStar xHat = ε * Real.cos α₁ - r := by
    rw [ellipseProblem_obj]
    have hθ0 : θStar 0 = Real.cos α₁ := rfl
    have hθ1 : θStar 1 = Real.sin α₁ := rfl
    have hx0 : xHat 0 = ε - ε ^ 2 * Real.cos α₁ / r := rfl
    have hx1 : xHat 1 = -Real.sin α₁ / r := rfl
    rw [hθ0, hθ1, hx0, hx1]
    have hcalc : Real.cos α₁ * (ε - ε ^ 2 * Real.cos α₁ / r) + Real.sin α₁ * (-Real.sin α₁ / r) =
        ε * Real.cos α₁ - (ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) / r := by
      field_simp [hr_pos.ne']
      ring
    rw [hcalc, ← hr_sq, sq, mul_div_cancel_right₀ r hr_pos.ne']
  have hxHat_opt : xHat ∈ (ellipseProblem ε).optSet θStar () := by
    rw [ForwardProblem.mem_optSet_iff]
    refine ⟨hxHat_feas, fun y hy ↦ ?_⟩
    rw [mem_ellipseProblem_feasible_iff] at hy
    rw [hxHat_obj, ellipseProblem_obj]
    have hθ0 : θStar 0 = Real.cos α₁ := rfl
    have hθ1 : θStar 1 = Real.sin α₁ := rfl
    rw [hθ0, hθ1]
    set u₀ : ℝ := (y 0 - ε) / ε
    set u₁ : ℝ := y 1
    have hu_sq : u₀ ^ 2 + u₁ ^ 2 ≤ 1 := hy
    have hy0_eq : y 0 = ε + ε * u₀ := by
      simp only [u₀]
      field_simp [hε.ne']
      ring
    have hcs : ((ε * Real.cos α₁) * u₀ + Real.sin α₁ * u₁) ^ 2 ≤
        (ε ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) * (u₀ ^ 2 + u₁ ^ 2) := by
      nlinarith [sq_nonneg ((ε * Real.cos α₁) * u₁ - Real.sin α₁ * u₀)]
    have hcs_r : ((ε * Real.cos α₁) * u₀ + Real.sin α₁ * u₁) ^ 2 ≤ r ^ 2 := by
      rw [hr_sq]
      nlinarith
    have hneg_le : -r ≤ (ε * Real.cos α₁) * u₀ + Real.sin α₁ * u₁ := by
      nlinarith
    have hy_eq : Real.cos α₁ * y 0 + Real.sin α₁ * y 1 =
        ε * Real.cos α₁ + ((ε * Real.cos α₁) * u₀ + Real.sin α₁ * u₁) := by
      rw [hy0_eq]
      simp only [u₁]
      ring
    linarith
  exact ⟨hθStar_norm, hxHat_opt, hxHat_obj⟩

private lemma ellipseProblem_zero_mem_robustOptSet {ε α₁ : ℝ} (hε : 0 < ε)
    (h0 : 0 ≤ α₁) (hα₁ : α₁ ≤ Real.pi) :
    let θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (ellipseProblem ε).robustOptSet (sphericalCap θBar α₁) () := by
  set θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hθBar_norm : ‖θBar‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hrob0 : (ellipseProblem ε).robustObj (sphericalCap θBar α₁) 0 = 0 := by
    have hobj0 : ∀ θ, (ellipseProblem ε).obj θ 0 = 0 := fun θ ↦ by simp [ellipseProblem_obj]
    have hC_ne : (sphericalCap θBar α₁).Nonempty := ⟨θBar, mem_sphericalCap_self hθBar_norm α₁⟩
    refine le_antisymm ((ellipseProblem ε).robustObj_le hC_ne fun θ _ ↦ (hobj0 θ).le) ?_
    rw [← hobj0 θBar]
    exact (ellipseProblem ε).obj_le_robustObj (isCompact_sphericalCap θBar α₁)
      (mem_sphericalCap_self hθBar_norm α₁)
  rw [ForwardProblem.mem_robustOptSet_iff]
  refine ⟨ellipseProblem_zero_mem hε.ne', fun y hy ↦ ?_⟩
  rw [hrob0]
  have hy0_nonneg : 0 ≤ y 0 := ellipseProblem_x0_nonneg hε hy
  by_cases hle : α₁ ≤ Real.pi / 2
  · have hcos_nonneg : 0 ≤ Real.cos α₁ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    have hsin_nonneg : 0 ≤ Real.sin α₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    set θPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α₁, Real.sin α₁]
    set θMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α₁, -Real.sin α₁]
    have hθPlus_mem : θPlus ∈ sphericalCap θBar α₁ :=
      mem_sphericalCap_e1 (Real.cos_sq_add_sin_sq α₁) le_rfl
    have hθMinus_mem : θMinus ∈ sphericalCap θBar α₁ :=
      mem_sphericalCap_e1 (by simp [Real.cos_sq_add_sin_sq α₁]) le_rfl
    have hlePlus :=
      (ellipseProblem ε).obj_le_robustObj (isCompact_sphericalCap θBar α₁) hθPlus_mem (x := y)
    have hleMinus :=
      (ellipseProblem ε).obj_le_robustObj (isCompact_sphericalCap θBar α₁) hθMinus_mem (x := y)
    rw [ellipseProblem_obj] at hlePlus hleMinus
    have hp0 : θPlus 0 = Real.cos α₁ := rfl
    have hp1 : θPlus 1 = Real.sin α₁ := rfl
    have hm0 : θMinus 0 = Real.cos α₁ := rfl
    have hm1 : θMinus 1 = -Real.sin α₁ := rfl
    rw [hp0, hp1] at hlePlus
    rw [hm0, hm1] at hleMinus
    have havg : Real.cos α₁ * y 0 ≤ (ellipseProblem ε).robustObj (sphericalCap θBar α₁) y := by
      linarith
    exact (mul_nonneg hcos_nonneg hy0_nonneg).trans havg
  · push Not at hle
    set θPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    set θMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    have hcos_nonpos : Real.cos α₁ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle.le (by linarith [Real.pi_pos, hα₁])
    have hθPlus_mem : θPlus ∈ sphericalCap θBar α₁ :=
      mem_sphericalCap_e1 (by norm_num) hcos_nonpos
    have hθMinus_mem : θMinus ∈ sphericalCap θBar α₁ :=
      mem_sphericalCap_e1 (by norm_num) hcos_nonpos
    have hlePlus :=
      (ellipseProblem ε).obj_le_robustObj (isCompact_sphericalCap θBar α₁) hθPlus_mem (x := y)
    have hleMinus :=
      (ellipseProblem ε).obj_le_robustObj (isCompact_sphericalCap θBar α₁) hθMinus_mem (x := y)
    rw [ellipseProblem_obj] at hlePlus hleMinus
    have hp0 : θPlus 0 = 0 := rfl
    have hp1 : θPlus 1 = 1 := rfl
    have hm0 : θMinus 0 = 0 := rfl
    have hm1 : θMinus 1 = -1 := rfl
    rw [hp0, hp1] at hlePlus
    rw [hm0, hm1] at hleMinus
    linarith

/-- Formal counterexample on a smooth strictly convex ellipse showing that for
`α₁ = arcsin (1 / 5) ∈ (0, π / 6)`, every standing and local assumption of the optimality-gap
bounds holds with `η = 0` and `σ = 0`, yet both the literal POG bound and the literal AOG bound
fail strictly. -/
theorem not_thm_pog_literal_small_angle :
    let P := ellipseProblem (1 / 100)
    let μ : Measure Unit := Measure.dirac ()
    let α₁ : ℝ := Real.arcsin (1 / 5)
    let θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α₁, Real.sin α₁]
    let θHat : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ θStar
    let u : Unit → Unit := fun _ ↦ ()
    let r : ℝ := √((1 / 100 : ℝ) ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2)
    let xHat : Unit → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![1 / 100 - (1 / 100) ^ 2 * Real.cos α₁ / r, -Real.sin α₁ / r]
    let xCIO : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    0 < α₁ ∧ α₁ < Real.pi / 6 ∧
      ‖θBar‖ = 1 ∧
      (∀ ω, u ω ∈ Set.univ) ∧
      (∀ ω, ‖θHat ω‖ = 1) ∧
      (∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω)) ∧
      (∀ ω, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω)) ∧
      P.HasBoundedInvFeasSet Set.univ 0 ∧
      HasBoundedDivergence μ θHat θStar 0 ∧
      (∀ ω, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty) ∧
      ((0 - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          0 * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) <
        P.perceivedOptGap μ θHat xCIO xHat) ∧
      ((2 - 2 * Real.cos (2 * α₁) + 0 + 0) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          (0 + 0) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) <
        P.actualOptGap μ θStar xCIO xHat) := by
  set P := ellipseProblem (1 / 100)
  set μ : Measure Unit := Measure.dirac ()
  set α₁ : ℝ := Real.arcsin (1 / 5)
  set θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α₁, Real.sin α₁]
  set θHat : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ θStar
  set u : Unit → Unit := fun _ ↦ ()
  set r : ℝ := √((1 / 100 : ℝ) ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2)
  set xHat : Unit → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![1 / 100 - (1 / 100) ^ 2 * Real.cos α₁ / r, -Real.sin α₁ / r]
  set xCIO : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hα₁_pos : 0 < α₁ := Real.arcsin_pos.mpr (by norm_num)
  have hα₁_lt : α₁ < Real.pi / 6 := by
    have h_pi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hle : α₁ ≤ Real.pi / 6 := by
      rw [← h_pi6]
      exact Real.arcsin_le_arcsin (by norm_num)
    have hne : α₁ ≠ Real.pi / 6 := by
      intro heq
      have h1 : Real.sin α₁ = 1 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
      have h2 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
      rw [heq] at h1
      linarith
    exact lt_of_le_of_ne hle hne
  have hsin_eq : Real.sin α₁ = 1 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_sq : Real.cos α₁ ^ 2 = 24 / 25 := by
    have h := Real.cos_sq_add_sin_sq α₁
    rw [hsin_eq] at h
    linarith
  have hcos_2α₁ : Real.cos (2 * α₁) = 23 / 25 := by
    rw [Real.cos_two_mul', hsin_eq]
    norm_num
    linarith [hcos_sq]
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨hθStar_norm, hxHat_opt, hxHat_obj⟩ := ellipseProblem_opt_at_angle α₁ hε
  have hθBar_norm : ‖θBar‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hxCIO_rob : ∀ ω, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω) :=
    fun _ ↦ ellipseProblem_zero_mem_robustOptSet hε hα₁_pos.le
      (hα₁_lt.le.trans (by linarith [Real.pi_pos]))
  have hη : P.HasBoundedInvFeasSet Set.univ 0 := ellipseProblem_unique_invFeasSet hε
  have hσ : HasBoundedDivergence μ θHat θStar 0 := by
    rw [hasBoundedDivergence_iff, integral_dirac]
    simp [θHat]
  have hθStar_cap : θStar ∈ sphericalCap θBar α₁ :=
    mem_sphericalCap_e1 (Real.cos_sq_add_sin_sq α₁) le_rfl
  have hcov : ∀ ω, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty :=
    fun _ ↦ ⟨θStar, P.mem_invFeasSet_iff.mpr ⟨hxHat_opt, hθStar_norm⟩, hθStar_cap⟩
  have hobj_xCIO : P.obj θStar (xCIO ()) = 0 := by simp [P, xCIO, ellipseProblem_obj]
  have hpog_val : P.perceivedOptGap μ θHat xCIO xHat = r - (1 / 100) * Real.cos α₁ := by
    rw [ForwardProblem.perceivedOptGap_def, integral_dirac]
    simp only [θHat, hobj_xCIO]
    rw [hxHat_obj]
    ring
  have haog_val : P.actualOptGap μ θStar xCIO xHat = r - (1 / 100) * Real.cos α₁ := by
    rw [ForwardProblem.actualOptGap_def, integral_dirac]
    simp only [hobj_xCIO]
    rw [hxHat_obj]
    ring
  have hr_eq : r = √(10024 / 250000) := by
    change √((1 / 100 : ℝ) ^ 2 * Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) = √(10024 / 250000)
    rw [hcos_sq, hsin_eq]
    norm_num
  have hr_gt : (1 / 5 : ℝ) < r := by
    rw [hr_eq]
    have h1 : (1 / 5 : ℝ) = √(10000 / 250000) := by
      rw [show (10000 / 250000 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos_lt_one : Real.cos α₁ < 1 := by
    nlinarith [hcos_sq]
  have hgap_gt : (19 / 100 : ℝ) < r - (1 / 100) * Real.cos α₁ := by linarith
  have hlip_eq : ∫ ω, P.lipschitzConst (xHat ω) ∂μ = ‖xHat ()‖ := by
    rw [integral_dirac]
    exact ellipseProblem_lipschitzConst (1 / 100) (xHat ())
  have hxHat_norm_le : ‖xHat ()‖ ^ 2 ≤ 103 / 100 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    have hx0 : (xHat ()) 0 = 1 / 100 - (1 / 100) ^ 2 * Real.cos α₁ / r := rfl
    have hx1 : (xHat ()) 1 = -Real.sin α₁ / r := rfl
    rw [hx0, hx1]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0_le : (1 / 100 - (1 / 100) ^ 2 * Real.cos α₁ / r) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
      have hnonneg_x0 : 0 ≤ 1 / 100 - (1 / 100) ^ 2 * Real.cos α₁ / r := by
        have hcos_nonneg : 0 ≤ Real.cos α₁ := Real.cos_arcsin_nonneg (1 / 5)
        have h1 : (1 / 100) ^ 2 * Real.cos α₁ / r ≤ (1 / 100) ^ 2 * 1 / (1 / 5) := by
          gcongr
        linarith
      have hle_x0 : 1 / 100 - (1 / 100) ^ 2 * Real.cos α₁ / r ≤ 1 / 50 := by
        have hcos_nonneg : 0 ≤ Real.cos α₁ := Real.cos_arcsin_nonneg (1 / 5)
        have hpos_sub : 0 ≤ (1 / 100 : ℝ) ^ 2 * Real.cos α₁ / r := by positivity
        linarith
      nlinarith
    have h1_eq : (-Real.sin α₁ / r) ^ 2 = 10000 / 10024 := by
      rw [neg_div, neg_sq, div_pow, hsin_eq]
      have hr_sq : r ^ 2 = 10024 / 250000 := by
        rw [hr_eq, Real.sq_sqrt (by norm_num)]
      rw [hr_sq]
      norm_num
    nlinarith
  have hlip_lt : ‖xHat ()‖ < 11 / 10 := by
    have hsq : ‖xHat ()‖ ^ 2 < (11 / 10 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg (xHat ())]
  have hlip_int_lt : ∫ ω, P.lipschitzConst (xHat ω) ∂μ < 11 / 10 := by
    rw [hlip_eq]
    exact hlip_lt
  have hrhs_lt : (0 - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
      0 * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) < 19 / 100 := by
    rw [hcos_2α₁, zero_mul, add_zero]
    have hcoeff : (0 - 2 * ((23 : ℝ) / 25) + 2) = 4 / 25 := by norm_num
    rw [hcoeff]
    linarith [hlip_int_lt]
  have hrhs_aog_lt : (2 - 2 * Real.cos (2 * α₁) + 0 + 0) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
      (0 + 0) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) < 19 / 100 := by
    rw [hcos_2α₁]
    norm_num at hlip_int_lt ⊢
    linarith [hlip_int_lt]
  refine ⟨hα₁_pos, hα₁_lt, hθBar_norm, fun _ ↦ Set.mem_univ _, fun _ ↦ hθStar_norm,
    fun _ ↦ hxHat_opt, hxCIO_rob, hη, hσ, hcov, ?_, ?_⟩
  · change (0 - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
        0 * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) < P.perceivedOptGap μ θHat xCIO xHat
    rw [hpog_val]
    linarith [hrhs_lt, hgap_gt]
  · change (2 - 2 * Real.cos (2 * α₁) + 0 + 0) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
        (0 + 0) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) < P.actualOptGap μ θStar xCIO xHat
    rw [haog_val]
    linarith [hrhs_aog_lt, hgap_gt]

/-- Formal counterexample on the unit disk (`ε = 1`) showing that at `α₁ = π`, every standing
and local assumption of the optimality-gap bounds holds with `η = 0` and `σ = 0`, while
`2 - 2 cos (2π) = 0`, so both literal paper bounds equal `0` strictly below the true gap `2`. -/
theorem not_thm_pog_literal_pi :
    let P := ellipseProblem 1
    let μ : Measure Unit := Measure.dirac ()
    let α₁ : ℝ := Real.pi
    let θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let θHat : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ θStar
    let u : Unit → Unit := fun _ ↦ ()
    let xHat : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let xCIO : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    0 < α₁ ∧ α₁ ≤ Real.pi ∧
      ‖θBar‖ = 1 ∧
      (∀ ω, u ω ∈ Set.univ) ∧
      (∀ ω, ‖θHat ω‖ = 1) ∧
      (∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω)) ∧
      (∀ ω, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω)) ∧
      P.HasBoundedInvFeasSet Set.univ 0 ∧
      HasBoundedDivergence μ θHat θStar 0 ∧
      (∀ ω, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty) ∧
      ((0 - 2 * Real.cos (2 * α₁) + 2) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          0 * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) <
        P.perceivedOptGap μ θHat xCIO xHat) ∧
      ((2 - 2 * Real.cos (2 * α₁) + 0 + 0) * (∫ ω, P.lipschitzConst (xHat ω) ∂μ) +
          (0 + 0) * (∫ ω, P.lipschitzConst (xCIO ω) ∂μ) <
        P.actualOptGap μ θStar xCIO xHat) := by
  set P := ellipseProblem 1
  set μ : Measure Unit := Measure.dirac ()
  set α₁ : ℝ := Real.pi
  set θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  set θHat : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ θStar
  set u : Unit → Unit := fun _ ↦ ()
  set xHat : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
  set xCIO : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hθBar_norm : ‖θBar‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hθStar_norm : ‖θStar‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hxHat_opt : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω) := by
    intro _
    rw [ForwardProblem.mem_optSet_iff]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [mem_ellipseProblem_feasible_iff]
      have hx0 : (xHat ()) 0 = 2 := rfl
      have hx1 : (xHat ()) 1 = 0 := rfl
      rw [hx0, hx1]
      norm_num
    · rw [ellipseProblem_obj, ellipseProblem_obj]
      have h0' : θStar 0 = -1 := rfl
      have h1' : θStar 1 = 0 := rfl
      have hx0 : (xHat ()) 0 = 2 := rfl
      have hx1 : (xHat ()) 1 = 0 := rfl
      change θStar 0 * (xHat ()) 0 + θStar 1 * (xHat ()) 1 ≤ θStar 0 * y 0 + θStar 1 * y 1
      rw [h0', h1', hx0, hx1]
      rw [mem_ellipseProblem_feasible_iff] at hy
      have hsq : (y 0 - 1) ^ 2 ≤ 1 := by
        have hy1 : 0 ≤ y 1 ^ 2 := sq_nonneg (y 1)
        linarith
      have hy0_le : y 0 ≤ 2 := by
        have habs : |y 0 - 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hsq
        linarith [(abs_le.mp habs).2]
      linarith
  have hxCIO_rob : ∀ ω, xCIO ω ∈ P.robustOptSet (sphericalCap θBar α₁) (u ω) :=
    fun _ ↦ ellipseProblem_zero_mem_robustOptSet one_pos Real.pi_pos.le le_rfl
  have hη : P.HasBoundedInvFeasSet Set.univ 0 := ellipseProblem_unique_invFeasSet one_pos
  have hσ : HasBoundedDivergence μ θHat θStar 0 := by
    rw [hasBoundedDivergence_iff, integral_dirac]
    simp [θHat]
  have hθStar_cap : θStar ∈ sphericalCap θBar α₁ :=
    mem_sphericalCap_e1 (by norm_num) (by simp [α₁])
  have hcov : ∀ ω, (P.invFeasSet (xHat ω) (u ω) ∩ sphericalCap θBar α₁).Nonempty :=
    fun ω ↦ ⟨θStar, P.mem_invFeasSet_iff.mpr ⟨hxHat_opt ω, hθStar_norm⟩,
      hθStar_cap⟩
  have hcos_2pi : Real.cos (2 * α₁) = 1 := by
    change Real.cos (2 * Real.pi) = 1
    exact Real.cos_two_pi
  have hpog : P.perceivedOptGap μ θHat xCIO xHat = 2 := by
    rw [ForwardProblem.perceivedOptGap_def, integral_dirac, ellipseProblem_obj, ellipseProblem_obj]
    have h0' : θStar 0 = -1 := rfl
    have h1' : θStar 1 = 0 := rfl
    have hx0 : (xHat ()) 0 = 2 := rfl
    have hx1 : (xHat ()) 1 = 0 := rfl
    simp [θHat, xCIO, h0', h1', hx0, hx1]
  have haog : P.actualOptGap μ θStar xCIO xHat = 2 := by
    rw [ForwardProblem.actualOptGap_def, integral_dirac, ellipseProblem_obj, ellipseProblem_obj]
    have h0' : θStar 0 = -1 := rfl
    have h1' : θStar 1 = 0 := rfl
    have hx0 : (xHat ()) 0 = 2 := rfl
    have hx1 : (xHat ()) 1 = 0 := rfl
    simp [xCIO, h0', h1', hx0, hx1]
  refine ⟨Real.pi_pos, le_rfl, hθBar_norm, fun _ ↦ Set.mem_univ _, fun _ ↦ hθStar_norm,
    hxHat_opt, hxCIO_rob, hη, hσ, hcov, ?_, ?_⟩
  · rw [hcos_2pi, hpog]
    norm_num
  · rw [hcos_2pi, haog]
    norm_num

end Counterexamples

/-! ### Continuous-Distribution Non-Vacuity Witness for POG and AOG Bounds -/

section NonVacuity

/-- Uniform probability measure on `(-π / 4, π / 4)`. -/
def arcQuarterMeasure : Measure ℝ :=
  ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4))

lemma arcQuarterMeasure_def :
    arcQuarterMeasure =
      ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) := rfl

private lemma isProbabilityMeasure_arcQuarterMeasure : IsProbabilityMeasure arcQuarterMeasure := by
  refine ⟨?_⟩
  rw [arcQuarterMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (2 / Real.pi) * (Real.pi / 4 - -(Real.pi / 4)) = 1 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hmul, ENNReal.ofReal_one]

private lemma nullSingletonClass_arcQuarterMeasure : NullSingletonClass arcQuarterMeasure := by
  refine ⟨fun r ↦ ?_⟩
  rw [arcQuarterMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton r)]
  have h0 : volume ({r} ∩ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [h0, mul_zero]

/-- Joint non-vacuity witness on `ellipseProblem 1` under the atomless uniform angle distribution
`arcQuarterMeasure` on `(-π / 4, π / 4)` at `α₁ = π / 4 ∈ [π / 6, π / 2]`: all hypotheses of
`conformalIO_pog_aog_bounds_of_prob` and `conformalIO_pog_aog_bounds_cos` hold simultaneously with
unit-probability spherical cap coverage and both sharp and cosine upper bounds. -/
theorem exists_conformalIO_pog_aog_bounds_witness :
    let P := ellipseProblem 1
    let μ := arcQuarterMeasure
    let α₁ : ℝ := Real.pi / 4
    let θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
    let θHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun δ ↦ WithLp.toLp 2 ![Real.cos δ, Real.sin δ]
    let u : ℝ → Unit := fun _ ↦ ()
    let xHat : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun δ ↦ WithLp.toLp 2 ![1 - Real.cos δ, -Real.sin δ]
    let xOptStar : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![1 - Real.cos (Real.pi / 6), -Real.sin (Real.pi / 6)]
    let xCIO : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      Real.pi / 6 ≤ α₁ ∧ α₁ ≤ Real.pi / 2 ∧
      ‖θBar‖ = 1 ∧
      (∀ δ, ‖θHat δ‖ = 1) ∧
      (∀ δ, xHat δ ∈ P.optSet (θHat δ) (u δ)) ∧
      (∀ δ, xOptStar δ ∈ P.optSet θStar (u δ)) ∧
      (∀ δ, xCIO δ ∈ P.robustOptSet (sphericalCap θBar α₁) (u δ)) ∧
      P.HasBoundedInvFeasSet Set.univ 0 ∧
      HasBoundedDivergence μ θHat θStar 2 ∧
      μ {δ | (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty} = 1 ∧
      MeasurableSet {δ | (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty} ∧
      (P.perceivedOptGap μ θHat xCIO xHat ≤
          (0 + 2 * Real.sin (min α₁ (Real.pi / 2))) * (∫ δ, P.lipschitzConst (xHat δ) ∂μ) +
            0 * (∫ δ, P.lipschitzConst (xCIO δ) ∂μ) ∧
        P.actualOptGap μ θStar xCIO xOptStar ≤
          (2 * Real.sin (min α₁ (Real.pi / 2)) + 0 + 2) *
              (∫ δ, P.lipschitzConst (xOptStar δ) ∂μ) +
            (0 + 2) * (∫ δ, P.lipschitzConst (xCIO δ) ∂μ)) ∧
      (P.perceivedOptGap μ θHat xCIO xHat ≤
          (0 - 2 * Real.cos (2 * α₁) + 2) * (∫ δ, P.lipschitzConst (xHat δ) ∂μ) +
            0 * (∫ δ, P.lipschitzConst (xCIO δ) ∂μ) ∧
        P.actualOptGap μ θStar xCIO xOptStar ≤
          (2 - 2 * Real.cos (2 * α₁) + 0 + 2) * (∫ δ, P.lipschitzConst (xOptStar δ) ∂μ) +
            (0 + 2) * (∫ δ, P.lipschitzConst (xCIO δ) ∂μ)) := by
  let _ : IsProbabilityMeasure arcQuarterMeasure := isProbabilityMeasure_arcQuarterMeasure
  set P := ellipseProblem 1
  set μ := arcQuarterMeasure
  set α₁ : ℝ := Real.pi / 4
  set θBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set θStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
  set θHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun δ ↦ WithLp.toLp 2 ![Real.cos δ, Real.sin δ]
  set u : ℝ → Unit := fun _ ↦ ()
  set xHat : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun δ ↦ WithLp.toLp 2 ![1 - Real.cos δ, -Real.sin δ]
  set xOptStar : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![1 - Real.cos (Real.pi / 6), -Real.sin (Real.pi / 6)]
  set xCIO : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hα₁_lo : Real.pi / 6 ≤ α₁ := by dsimp [α₁]; linarith [Real.pi_pos]
  have hα₁_hi : α₁ ≤ Real.pi / 2 := by dsimp [α₁]; linarith [Real.pi_pos]
  have h0 : 0 ≤ α₁ := by linarith [Real.pi_pos]
  have hθBar_norm : ‖θBar‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hθStar_norm : ‖θStar‖ = 1 := norm_toLp_two_eq_one (Real.cos_sq_add_sin_sq _)
  have hθHat_norm : ∀ δ, ‖θHat δ‖ = 1 := fun δ ↦ norm_toLp_two_eq_one (Real.cos_sq_add_sin_sq δ)
  have hxHat_eq : ∀ δ : ℝ, xHat δ =
      WithLp.toLp 2 ![1 - 1 ^ 2 * Real.cos δ / √(1 ^ 2 * Real.cos δ ^ 2 + Real.sin δ ^ 2),
        -Real.sin δ / √(1 ^ 2 * Real.cos δ ^ 2 + Real.sin δ ^ 2)] := fun δ ↦ by
    have hr1 : √(1 ^ 2 * Real.cos δ ^ 2 + Real.sin δ ^ 2) = 1 := by
      rw [one_pow, one_mul, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    dsimp [xHat]
    rw [hr1]
    simp
  have hxHat_opt : ∀ δ, xHat δ ∈ P.optSet (θHat δ) (u δ) := fun δ ↦ by
    rw [hxHat_eq δ]
    exact (ellipseProblem_opt_at_angle δ one_pos).2.1
  have hxOptStar_opt : ∀ δ, xOptStar δ ∈ P.optSet θStar (u δ) := fun _ ↦ by
    change xHat (Real.pi / 6) ∈ P.optSet θStar ()
    rw [hxHat_eq (Real.pi / 6)]
    exact (ellipseProblem_opt_at_angle (Real.pi / 6) one_pos).2.1
  have hxCIO_rob : ∀ δ, xCIO δ ∈ P.robustOptSet (sphericalCap θBar α₁) (u δ) :=
    fun _ ↦ ellipseProblem_zero_mem_robustOptSet one_pos h0 (by linarith [Real.pi_pos])
  have hη : P.HasBoundedInvFeasSet Set.univ 0 := ellipseProblem_unique_invFeasSet one_pos
  have hσ : HasBoundedDivergence μ θHat θStar 2 := by
    rw [hasBoundedDivergence_iff]
    have h1 : ‖∫ δ, θHat δ ∂μ‖ ≤ 1 := by
      calc
        ‖∫ δ, θHat δ ∂μ‖ ≤ ∫ δ, ‖θHat δ‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ _, (1 : ℝ) ∂μ := by simp [hθHat_norm]
        _ = 1 := by simp
    calc
      ‖(∫ δ, θHat δ ∂μ) - θStar‖ ≤ ‖∫ δ, θHat δ ∂μ‖ + ‖θStar‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith [hθStar_norm]
      _ = 2 := by norm_num
  have hinv_eq : ∀ δ, P.invFeasSet (xHat δ) () = {θHat δ} := fun δ ↦ by
    have hmem : θHat δ ∈ P.invFeasSet (xHat δ) () :=
      P.mem_invFeasSet_iff.mpr ⟨hxHat_opt δ, hθHat_norm δ⟩
    ext θ'
    rw [Set.mem_singleton_iff]
    refine ⟨fun hθ' ↦ ?_, fun hEq ↦ hEq ▸ hmem⟩
    have hd := (P.hasBoundedInvFeasSet_iff Set.univ 0).mp hη () (Set.mem_univ _) (xHat δ)
      (P.optSet_subset_feasible _ _ (hxHat_opt δ)) θ' hθ' (θHat δ) hmem
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)
  have hcov_set_eq :
      {δ | (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty} =
        {δ | Real.cos α₁ ≤ Real.cos δ} := by
    ext δ
    simp only [u, hinv_eq δ, Set.singleton_inter_nonempty, mem_sphericalCap_iff,
      hθHat_norm δ, true_and, Set.mem_ofPred_eq]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h0' : (θHat δ) 0 = Real.cos δ := rfl
    have b0 : θBar 0 = 1 := rfl
    have b1 : θBar 1 = 0 := rfl
    simp [h0', b0, b1]
  have hcov_meas :
      MeasurableSet {δ | (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty} := by
    rw [hcov_set_eq]
    exact measurableSet_le measurable_const Real.continuous_cos.measurable
  have hcov_prob :
      μ {δ | (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty} = 1 := by
    rw [← prob_compl_eq_zero_iff hcov_meas]
    have hsub :
        {δ | (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty}ᶜ ⊆
          (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4))ᶜ := by
      rw [hcov_set_eq]
      intro δ hnot hmem
      apply hnot
      change Real.cos α₁ ≤ Real.cos δ
      have habs : |δ| ≤ Real.pi / 4 := abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩
      rw [← Real.cos_abs δ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg δ, by linarith [Real.pi_pos]⟩
        ⟨h0, by linarith [Real.pi_pos]⟩ habs
    refine measure_mono_null hsub ?_
    dsimp [μ]
    rw [arcQuarterMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty, mul_zero]
  have hcov_ae :
      ∀ᵐ δ ∂μ, (P.invFeasSet (xHat δ) (u δ) ∩ sphericalCap θBar α₁).Nonempty :=
    nonempty_inter_sphericalCap_ae_of_prob P μ hcov_prob hcov_meas
  have hθHat_cont : Continuous θHat :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
  have hxHat_cont : Continuous xHat :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.sub Real.continuous_cos
      · exact Real.continuous_sin.neg
  have hθInt : Integrable θHat μ :=
    Integrable.of_bound hθHat_cont.aestronglyMeasurable 1 (ae_of_all μ fun δ ↦ (hθHat_norm δ).le)
  have hxHat_norm_le : ∀ δ, ‖xHat δ‖ ≤ 2 := fun δ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hx0 : (xHat δ) 0 = 1 - Real.cos δ := rfl
    have hx1 : (xHat δ) 1 = -Real.sin δ := rfl
    rw [hx0, hx1]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq δ
    have hcos := (abs_le.mp (Real.abs_cos_le_one δ)).1
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hIntHat : Integrable (fun δ ↦ P.lipschitzConst (xHat δ)) μ := by
    have heq : (fun δ ↦ P.lipschitzConst (xHat δ)) = fun δ ↦ ‖xHat δ‖ :=
      funext fun δ ↦ ellipseProblem_lipschitzConst 1 (xHat δ)
    rw [heq]
    exact Integrable.of_bound (continuous_norm.comp hxHat_cont).aestronglyMeasurable 2
      (ae_of_all μ fun δ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hxHat_norm_le δ)
  have hIntStar : Integrable (fun δ ↦ P.lipschitzConst (xOptStar δ)) μ := by
    dsimp only [xOptStar]
    exact integrable_const _
  have hIntCIO : Integrable (fun δ ↦ P.lipschitzConst (xCIO δ)) μ := by
    dsimp only [xCIO]
    exact integrable_const _
  have hIntAOG : Integrable (fun δ ↦ P.obj θStar (xCIO δ) - P.obj θStar (xOptStar δ)) μ := by
    dsimp only [xCIO, xOptStar]
    exact integrable_const _
  have hIntPOG : Integrable (fun δ ↦ P.obj (θHat δ) (xCIO δ) - P.obj (θHat δ) (xHat δ)) μ := by
    have heq : (fun δ ↦ P.obj (θHat δ) (xCIO δ) - P.obj (θHat δ) (xHat δ)) =
        fun δ ↦ 1 - Real.cos δ := by
      funext δ
      dsimp [P, xCIO, θHat, xHat]
      rw [ellipseProblem_obj, ellipseProblem_obj]
      have hc0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
      have hc1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      have ht0 : (WithLp.toLp 2 ![Real.cos δ, Real.sin δ] : EuclideanSpace ℝ (Fin 2)) 0 =
          Real.cos δ := rfl
      have ht1 : (WithLp.toLp 2 ![Real.cos δ, Real.sin δ] : EuclideanSpace ℝ (Fin 2)) 1 =
          Real.sin δ := rfl
      have hx0 : (WithLp.toLp 2 ![1 - Real.cos δ, -Real.sin δ] : EuclideanSpace ℝ (Fin 2)) 0 =
          1 - Real.cos δ := rfl
      have hx1 : (WithLp.toLp 2 ![1 - Real.cos δ, -Real.sin δ] : EuclideanSpace ℝ (Fin 2)) 1 =
          -Real.sin δ := rfl
      rw [hc0, hc1, ht0, ht1, hx0, hx1]
      linarith [Real.cos_sq_add_sin_sq δ]
    rw [heq]
    refine Integrable.of_bound (continuous_const.sub Real.continuous_cos).aestronglyMeasurable 2 ?_
    refine ae_of_all μ fun δ ↦ ?_
    rw [Real.norm_eq_abs]
    have hcos := abs_le.mp (Real.abs_cos_le_one δ)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsharp := P.conformalIO_pog_aog_bounds_of_prob μ hθBar_norm h0
    (ae_of_all μ fun _ ↦ Set.mem_univ _) (ae_of_all μ hθHat_norm) (ae_of_all μ hxHat_opt)
    (ae_of_all μ hxCIO_rob)
    (ae_of_all μ fun δ ↦ P.optSet_subset_feasible _ _ (hxOptStar_opt δ))
    hη hσ hcov_prob hcov_meas hθInt hIntPOG hIntAOG hIntHat hIntStar hIntCIO
  have hcos := P.conformalIO_pog_aog_bounds_cos μ hθBar_norm hα₁_lo hα₁_hi
    (ae_of_all μ fun _ ↦ Set.mem_univ _) (ae_of_all μ hθHat_norm) (ae_of_all μ hxHat_opt)
    (ae_of_all μ hxCIO_rob)
    (ae_of_all μ fun δ ↦ P.optSet_subset_feasible _ _ (hxOptStar_opt δ))
    hη hσ hcov_ae hθInt hIntPOG hIntAOG hIntHat hIntStar hIntCIO
  exact ⟨isProbabilityMeasure_arcQuarterMeasure, nullSingletonClass_arcQuarterMeasure,
    hα₁_lo, hα₁_hi, hθBar_norm, hθHat_norm, hxHat_opt, hxOptStar_opt, hxCIO_rob,
    hη, hσ, hcov_prob, hcov_meas, hsharp, hcos⟩

end NonVacuity

end Papers.arxiv_2402_01489
