module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23210.GatingConvergence
public import Papers.arxiv_2605_23210.LidarModel
public import Papers.arxiv_2605_23210.MLEEfficiency
public import Papers.arxiv_2605_23210.OneStepEfficiency
public import Papers.arxiv_2605_23210.WrappedGaussianPulse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Lidar Asymptotic Bounds, Efficiency Corollary, and Intended-Domain Witness

Formalizes Corollary `cor:lidar_bounds_and_efficiency` (`main.tex` L711–714) of Jorgensen and
Johnson (`arXiv:2605.23210v1`) and verifies joint intended-domain non-vacuity of the full
DED + single-photon lidar assumptions:

* `cor_lidar_fisher_posDef` and `cor_lidar_bounds_and_efficiency`: combines
  `lidar_hasDEDLANAssumptions` with `ded_hajek_convolution`, `ded_hajek_lower_bound`,
  `ded_local_asymptotic_minimax`, `ded_local_asymptotic_minimax_sq_trace`, `ded_mle_efficient`,
  and `ded_onestep_efficient` for any lidar DED process satisfying `ass:lidar`.
* `wrappedGaussianPulse_satisfies_lidar_pulse`: packages the Section 5.4 wrapped-Gaussian pulse
  shape (`eq:wrapped_gaussian`) against all pulse regularity hypotheses of `ass:lidar` (1).
* `exists_lidar_ded_joint_witness`: constructs a non-degenerate `d = 3`, `K = 4`, `D = 1`
  single-photon lidar DED process on the canonical product probability space
  `(ℕ → Bool) × (ℕ → ℝ)` under free-running gating (`freeRunningGating 1`), proves all fields
  of `IsDEDProcess` and `HasLidarAssumptions` jointly (strict positivity of `γ θ₀ r` for all
  `r : Fin 4`, global parameter identifiability on the compact box `Θ`, full rank of the
  gradient span in `ℝ³`), and instantiates `cor_lidar_bounds_and_efficiency`.

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Corollary `cor:lidar_bounds_and_efficiency` -/

section LidarCorollary

variable {Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {f : ℝ → ℝ} {aMin aMax tauMin tauMax bMin bMax : ℝ}
  {p : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ}
  {P : EuclideanSpace ℝ (Fin 3) → Measure Ω}
  {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
  {γ : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ}
  {θ₀ : EuclideanSpace ℝ (Fin 3)}

/-- Positive definiteness of the lidar Fisher information rate matrix `I₀ = I(θ₀; γ(θ₀))`
under `ass:lidar` (`main.tex` L696–710). -/
theorem cor_lidar_fisher_posDef
    (hLidar : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    (fisherInfoRate K p (fun θ r ↦ lidarRate f θ r.1) (γ θ₀) θ₀).PosDef :=
  (lidar_hasDEDLANAssumptions hLidar).fisherInfoRate_posDef

/-- **Corollary (`cor:lidar_bounds_and_efficiency`, `main.tex` L711–714)**:
For any DED process satisfying `ass:lidar` (`HasLidarAssumptions`), the Hájek convolution
theorem (`thm:hajek_convolution`), Hájek risk lower bound (`cor:hajek_lower_bound`), local
asymptotic minimax theorems (`thm:local_asymptotic_minimax`), MLE efficiency
(`thm:mle_efficient`), and one-step estimator efficiency (`thm:onestep_efficient`) all hold with
efficient limiting distribution `N(0, I₀⁻¹)`. -/
theorem cor_lidar_bounds_and_efficiency
    (hDED : IsDEDProcess K D hK (lidarThetaBox aMin aMax tauMin tauMax bMin bMax)
      p P Z G Y U Φ γ)
    (hLidar : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    let Θ := lidarThetaBox aMin aMax tauMin tauMax bMin bMax
    let lam : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ := fun θ r ↦ lidarRate f θ r.1
    let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
    let _ := hDED.isProbabilityMeasure hLidar.theta0_mem
    let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ T (P θ₀)
        (hDED.isProbabilityMeasure hLidar.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hLidar.theta0_mem T θ
    -- (1) Hájek convolution theorem (`thm:hajek_convolution`)
    (∀ (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 3))
      (M : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure M],
      IsRegularEstimator Θ P G Y θ₀ T_hat M →
      ∃! ν : Measure (EuclideanSpace ℝ (Fin 3)),
        IsProbabilityMeasure ν ∧ M = (multivariateGaussian 0 I₀_mat⁻¹).conv ν) ∧
    -- (2) Hájek risk lower bound (`cor:hajek_lower_bound`)
    (∀ (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 3))
      (M : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure M],
      IsRegularEstimator Θ P G Y θ₀ T_hat M →
      let g : ℝ → ℝ := fun b ↦ Filter.liminf (fun T : ℕ ↦
        ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop
      Tendsto g atTop atTop ∨ Matrix.trace I₀_mat⁻¹ ≤ ⨆ b : ℝ, g b) ∧
    -- (3) Local asymptotic minimax theorem for bowl-shaped losses (`thm:local_asymptotic_minimax`)
    (∀ (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 3))
      {W : EuclideanSpace ℝ (Fin 3) → ℝ}, IsBowlShaped W →
      ∫⁻ z, ENNReal.ofReal (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) ≤
        sSup ((fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
          ∫⁻ x, ENNReal.ofReal (W (Real.sqrt (T : ℝ) • (T_hat T x - θ)))
            ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ))))
          atTop) '' Set.Ici (0 : ℝ))) ∧
    -- (4) Local asymptotic minimax quadratic trace bound (`thm:local_asymptotic_minimax`)
    (∀ T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (Matrix.trace I₀_mat⁻¹) ≤
        sSup ((fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
          ∫⁻ x, ENNReal.ofReal ((T : ℝ) * ‖T_hat T x - θ‖ ^ 2)
            ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ))))
          atTop) '' Set.Ici (0 : ℝ))) ∧
    -- (5) Asymptotic efficiency of the DED MLE (`thm:mle_efficient`)
    (∀ θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 3),
      (∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
        IsDEDMLE K T p Θ x (θ_hat T x)) →
      TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) θ_hat θ₀ ∧
      TendstoInDistribution (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀)) atTop
        (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) (multivariateGaussian 0 I₀_mat⁻¹) ∧
      (∀ h : EuclideanSpace ℝ (Fin 3),
        TendstoInDistribution
          (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
          atTop (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))
          (multivariateGaussian 0 I₀_mat⁻¹)) ∧
      IsRegularEstimator Θ P G Y θ₀ θ_hat (multivariateGaussian 0 I₀_mat⁻¹)) ∧
    -- (6) Asymptotic efficiency of the one-step estimator (`thm:onestep_efficient`)
    (∀ θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 3),
      IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
        (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)) →
      TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
        (fun T x ↦ oneStepEstimator K T hK p lam (θ_tilde T) x) θ₀ ∧
      TendstoInDistribution
        (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀))
        atTop (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) (multivariateGaussian 0 I₀_mat⁻¹) ∧
      (∀ h : EuclideanSpace ℝ (Fin 3),
        TendstoInDistribution
          (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) •
            (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
          atTop (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))
          (multivariateGaussian 0 I₀_mat⁻¹)) ∧
      IsRegularEstimator Θ P G Y θ₀ (fun T ↦ oneStepEstimator K T hK p lam (θ_tilde T))
        (multivariateGaussian 0 I₀_mat⁻¹)) := by
  have hAss := lidar_hasDEDLANAssumptions hLidar
  refine ⟨fun T_hat M _ hReg ↦ ded_hajek_convolution hDED hAss hReg,
    fun T_hat M _ hReg ↦ ded_hajek_lower_bound hDED hAss hReg,
    fun T_hat _ hW ↦ ded_local_asymptotic_minimax hDED hAss T_hat hW,
    fun T_hat ↦ ded_local_asymptotic_minimax_sq_trace hDED hAss T_hat,
    fun _ hMLE ↦ ded_mle_efficient hDED hAss hMLE,
    fun _ hPilot ↦ ded_onestep_efficient hDED hAss hPilot⟩

/-- Verification that the wrapped-Gaussian pulse `wrappedGaussianPulse K σ` (`eq:wrapped_gaussian`)
satisfies all pulse-shape conditions of `ass:lidar` (1) for every `K > 0` and `σ > 0`. -/
theorem wrappedGaussianPulse_satisfies_lidar_pulse {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    Function.Periodic (wrappedGaussianPulse (K : ℝ) σ) (K : ℝ) ∧
    (∀ x : ℝ, 0 ≤ wrappedGaussianPulse (K : ℝ) σ x) ∧
    (∫ x in (0 : ℝ)..(K : ℝ), wrappedGaussianPulse (K : ℝ) σ x = 1) ∧
    ContDiff ℝ 3 (wrappedGaussianPulse (K : ℝ) σ) :=
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  ⟨wrappedGaussianPulse_periodic (K : ℝ) σ,
    fun x ↦ wrappedGaussianPulse_nonneg (K : ℝ) σ x,
    integral_wrappedGaussianPulse_eq_one hKpos hσ,
    contDiff_wrappedGaussianPulse hKpos hσ⟩

end LidarCorollary

/-! ### 2. Non-Degenerate Intended-Domain Witness (`d = 3`, `K = 4`, `D = 1`) -/

section JointWitness

/-- Smooth `4`-periodic cosine-modulated lidar pulse shape `f(x) = (1/4) (1 + (1/2) cos(π x / 2))`
used for the concrete `d = 3, K = 4, D = 1` intended-domain witness. -/
def witnessPulse (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (Real.pi * x / 2))

/-- Definitional equality for `witnessPulse`. -/
theorem witnessPulse_def :
    witnessPulse = fun x ↦ (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (Real.pi * x / 2)) := by rfl

@[simp, grind =]
theorem witnessPulse_apply (x : ℝ) :
    witnessPulse x = (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (Real.pi * x / 2)) := by rfl

private lemma witnessPulse_periodic : Function.Periodic witnessPulse (4 : ℝ) := by
  intro x
  rw [witnessPulse_apply, witnessPulse_apply]
  have harg : Real.pi * (x + 4) / 2 = Real.pi * x / 2 + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

private lemma witnessPulse_nonneg (x : ℝ) : 0 ≤ witnessPulse x := by
  rw [witnessPulse_apply]
  have hcos : -1 ≤ Real.cos (Real.pi * x / 2) := Real.neg_one_le_cos _
  linarith

private lemma witnessPulse_contDiff : ContDiff ℝ 3 witnessPulse := by
  rw [witnessPulse_def]
  fun_prop

private lemma hasDerivAt_witnessPulse_antideriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / 4 + (1 / (4 * Real.pi)) * Real.sin (Real.pi * t / 2))
      (witnessPulse x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const (4 : ℝ)
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact hmul.div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * Real.sin (Real.pi * t / 2))
      ((1 / (4 * Real.pi)) * (Real.cos (Real.pi * x / 2) * (Real.pi / 2))) x :=
    (hlin.sin).const_mul (1 / (4 * Real.pi))
  convert h1.add h2 using 1
  rw [witnessPulse_apply]
  field_simp [Real.pi_ne_zero]

private lemma integral_witnessPulse_eq_one : ∫ x in (0 : ℝ)..(4 : ℝ), witnessPulse x = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_witnessPulse_antideriv x)
    (witnessPulse_contDiff.continuous.intervalIntegrable _ _)]
  have h4 : Real.pi * 4 / 2 = 2 * Real.pi := by ring
  rw [h4, Real.sin_two_pi]
  norm_num

private lemma binnedPulse_witnessPulse_eq (τ : ℝ) (r : ℕ) :
    binnedPulse witnessPulse τ r =
      1 / 4 + (1 / (4 * Real.pi)) *
        (Real.cos (Real.pi * (τ - (r : ℝ)) / 2) - Real.sin (Real.pi * (τ - (r : ℝ)) / 2)) := by
  rw [binnedPulse_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_witnessPulse_antideriv x)
    (witnessPulse_contDiff.continuous.intervalIntegrable _ _)]
  have harg : Real.pi * (τ - (r : ℝ) + 1) / 2 = Real.pi * (τ - (r : ℝ)) / 2 + Real.pi / 2 := by
    ring
  rw [harg, Real.sin_add_pi_div_two]
  ring

private lemma binnedPulse_witnessPulse_phases (τ : ℝ) :
    let c := Real.cos (Real.pi * τ / 2)
    let s := Real.sin (Real.pi * τ / 2)
    binnedPulse witnessPulse τ 0 = 1 / 4 + (1 / (4 * Real.pi)) * (c - s) ∧
    binnedPulse witnessPulse τ 1 = 1 / 4 + (1 / (4 * Real.pi)) * (c + s) ∧
    binnedPulse witnessPulse τ 2 = 1 / 4 - (1 / (4 * Real.pi)) * (c - s) ∧
    binnedPulse witnessPulse τ 3 = 1 / 4 - (1 / (4 * Real.pi)) * (c + s) := by
  intro c s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binnedPulse_witnessPulse_eq]; simp [c, s]
  · rw [binnedPulse_witnessPulse_eq]
    have harg : Real.pi * (τ - (1 : ℕ)) / 2 = Real.pi * τ / 2 - Real.pi / 2 := by push_cast; ring
    rw [harg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    dsimp only [c, s]; ring
  · rw [binnedPulse_witnessPulse_eq]
    have harg : Real.pi * (τ - (2 : ℕ)) / 2 = Real.pi * τ / 2 - Real.pi := by push_cast; ring
    rw [harg, Real.cos_sub_pi, Real.sin_sub_pi]
    dsimp only [c, s]; ring
  · rw [binnedPulse_witnessPulse_eq]
    have harg : Real.pi * (τ - (3 : ℕ)) / 2 = (Real.pi * τ / 2 - Real.pi) - Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_sub_pi, Real.cos_sub_pi]
    dsimp only [c, s]; ring

private lemma witnessPulse_identifiable {θ θ₀ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ lidarThetaBox (1 / 2) 2 (1 / 2) (7 / 2) (1 / 4) 1)
    (hθ₀ : θ₀ ∈ lidarThetaBox (1 / 2) 2 (1 / 2) (7 / 2) (1 / 4) 1)
    (heq : ∀ r : Fin 4, lidarRate witnessPulse θ r.1 = lidarRate witnessPulse θ₀ r.1) :
    θ = θ₀ := by
  obtain ⟨ha, hτ, _hb⟩ := mem_lidarThetaBox_iff.mp hθ
  obtain ⟨ha₀, hτ₀, _hb₀⟩ := mem_lidarThetaBox_iff.mp hθ₀
  obtain ⟨hf0, hf1, hf2, hf3⟩ := binnedPulse_witnessPulse_phases (θ 1)
  obtain ⟨hg0, hg1, hg2, hg3⟩ := binnedPulse_witnessPulse_phases (θ₀ 1)
  have h0 := heq ⟨0, by norm_num⟩
  have h1 := heq ⟨1, by norm_num⟩
  have h2 := heq ⟨2, by norm_num⟩
  have h3 := heq ⟨3, by norm_num⟩
  simp only [lidarRate_apply] at h0 h1 h2 h3
  rw [hf0, hg0] at h0
  rw [hf1, hg1] at h1
  rw [hf2, hg2] at h2
  rw [hf3, hg3] at h3
  set c := Real.cos (Real.pi * θ 1 / 2)
  set s := Real.sin (Real.pi * θ 1 / 2)
  set c₀ := Real.cos (Real.pi * θ₀ 1 / 2)
  set s₀ := Real.sin (Real.pi * θ₀ 1 / 2)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmean : θ 0 / 4 + θ 2 = θ₀ 0 / 4 + θ₀ 2 := by linarith
  have hcos_eq : θ 0 * c = θ₀ 0 * c₀ := by
    have hsum : (θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c - s)) + θ 2) -
        (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c - s)) + θ 2) +
        ((θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c + s)) + θ 2) -
        (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c + s)) + θ 2)) =
        (θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2) -
        (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2) +
        ((θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2) -
        (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2)) := by
      rw [h0, h1, h2, h3]
    have hsimp : θ 0 * c / Real.pi = θ₀ 0 * c₀ / Real.pi := by
      have hL : (θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c - s)) + θ 2) -
          (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c - s)) + θ 2) +
          ((θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c + s)) + θ 2) -
          (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c + s)) + θ 2)) = θ 0 * c / Real.pi := by
        field_simp [hpi_ne]; ring
      have hR : (θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2) -
          (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2) +
          ((θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2) -
          (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2)) = θ₀ 0 * c₀ / Real.pi := by
        field_simp [hpi_ne]; ring
      linarith
    exact div_left_inj₀ hpi_ne |>.mp hsimp
  have hsin_eq : θ 0 * s = θ₀ 0 * s₀ := by
    have hdiff : ((θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c + s)) + θ 2) -
        (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c + s)) + θ 2)) -
        ((θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c - s)) + θ 2) -
        (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c - s)) + θ 2)) =
        ((θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2) -
        (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2)) -
        ((θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2) -
        (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2)) := by
      rw [h0, h1, h2, h3]
    have hsimp : θ 0 * s / Real.pi = θ₀ 0 * s₀ / Real.pi := by
      have hL : ((θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c + s)) + θ 2) -
          (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c + s)) + θ 2)) -
          ((θ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c - s)) + θ 2) -
          (θ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c - s)) + θ 2)) = θ 0 * s / Real.pi := by
        field_simp [hpi_ne]; ring
      have hR : ((θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2) -
          (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ + s₀)) + θ₀ 2)) -
          ((θ₀ 0 * (1 / 4 + 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2) -
          (θ₀ 0 * (1 / 4 - 1 / (4 * Real.pi) * (c₀ - s₀)) + θ₀ 2)) = θ₀ 0 * s₀ / Real.pi := by
        field_simp [hpi_ne]; ring
      linarith
    exact div_left_inj₀ hpi_ne |>.mp hsimp
  have ha_sq : (θ 0) ^ 2 = (θ₀ 0) ^ 2 := by
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcs₀ : c₀ ^ 2 + s₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    calc (θ 0) ^ 2 = (θ 0 * c) ^ 2 + (θ 0 * s) ^ 2 := by linear_combination -(θ 0) ^ 2 * hcs
      _ = (θ₀ 0 * c₀) ^ 2 + (θ₀ 0 * s₀) ^ 2 := by rw [hcos_eq, hsin_eq]
      _ = (θ₀ 0) ^ 2 := by linear_combination (θ₀ 0) ^ 2 * hcs₀
  have ha_eq : θ 0 = θ₀ 0 := by nlinarith [ha.1, ha₀.1]
  have hb_eq : θ 2 = θ₀ 2 := by linarith
  have ha_ne : θ₀ 0 ≠ 0 := by linarith [ha₀.1]
  have hc_eq : c = c₀ := mul_left_cancel₀ ha_ne (by rw [ha_eq] at hcos_eq; exact hcos_eq)
  have hs_eq : s = s₀ := mul_left_cancel₀ ha_ne (by rw [ha_eq] at hsin_eq; exact hsin_eq)
  have hcos_diff : Real.cos (Real.pi * (θ 1 - θ₀ 1) / 2) = 1 := by
    have hsub : Real.pi * (θ 1 - θ₀ 1) / 2 = Real.pi * θ 1 / 2 - Real.pi * θ₀ 1 / 2 := by ring
    rw [hsub, Real.cos_sub]
    dsimp only [c, s, c₀, s₀] at hc_eq hs_eq
    rw [hc_eq, hs_eq]
    simpa only [sq] using Real.cos_sq_add_sin_sq (Real.pi * θ₀ 1 / 2)
  have hτ_eq : θ 1 = θ₀ 1 := by
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_diff
    have hk_eq : (k : ℝ) * 4 = θ 1 - θ₀ 1 := by
      have : (k : ℝ) * (2 * Real.pi) = Real.pi * (θ 1 - θ₀ 1) / 2 := hk
      have hmul : Real.pi * ((k : ℝ) * 4) = Real.pi * (θ 1 - θ₀ 1) := by linarith
      exact mul_left_cancel₀ hpi_ne hmul
    have hk_lt : (k : ℝ) < 1 := by linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2]
    have hk_gt : -1 < (k : ℝ) := by linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2]
    have hk_int : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk_lt
      have h2 : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk_int
    simp only [Int.cast_zero, zero_mul] at hk_eq
    linarith
  ext i
  fin_cases i
  · exact ha_eq
  · exact hτ_eq
  · exact hb_eq

private lemma witnessPulse_span_eq_top :
    let θ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1 / 2]
    Submodule.span ℝ ((fun r : Fin 4 ↦ lidarGradVec witnessPulse θ₀ r.1) '' Set.univ) = ⊤ := by
  intro θ₀
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ ((fun r : Fin 4 ↦ lidarGradVec witnessPulse θ₀ r.1) '' Set.univ)
  have hmem (r : Fin 4) : lidarGradVec witnessPulse θ₀ r.1 ∈ S :=
    Submodule.subset_span ⟨r, Set.mem_univ r, rfl⟩
  have hv0 : lidarGradVec witnessPulse θ₀ 0 =
      WithLp.toLp 2 ![1 / 4 - 1 / (4 * Real.pi), -(1 / 8 : ℝ), 1] := by
    obtain ⟨hf0, _, _, _⟩ := binnedPulse_witnessPulse_phases 1
    ext i
    fin_cases i
    · simp only [lidarGradVec_apply, θ₀, WithLp.ofLp_toLp, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hf0, show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    · simp only [lidarGradVec_apply, θ₀, WithLp.ofLp_toLp, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, witnessPulse_apply, Nat.cast_zero, sub_zero]
      rw [show Real.pi * (1 + 1) / 2 = Real.pi by ring,
        show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.cos_pi, Real.cos_pi_div_two]
      ring
    · simp [lidarGradVec_apply]
  have hv1 : lidarGradVec witnessPulse θ₀ 1 =
      WithLp.toLp 2 ![1 / 4 + 1 / (4 * Real.pi), -(1 / 8 : ℝ), 1] := by
    obtain ⟨_, hf1, _, _⟩ := binnedPulse_witnessPulse_phases 1
    ext i
    fin_cases i
    · simp only [lidarGradVec_apply, θ₀, WithLp.ofLp_toLp, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hf1, show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    · simp only [lidarGradVec_apply, θ₀, WithLp.ofLp_toLp, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, witnessPulse_apply, Nat.cast_one, sub_self, zero_add]
      rw [show Real.pi * 1 / 2 = Real.pi / 2 by ring, mul_zero, zero_div,
        Real.cos_pi_div_two, Real.cos_zero]
      ring
    · simp [lidarGradVec_apply]
  have hv2 : lidarGradVec witnessPulse θ₀ 2 =
      WithLp.toLp 2 ![1 / 4 + 1 / (4 * Real.pi), 1 / 8, 1] := by
    obtain ⟨_, _, hf2, _⟩ := binnedPulse_witnessPulse_phases 1
    ext i
    fin_cases i
    · simp only [lidarGradVec_apply, θ₀, WithLp.ofLp_toLp, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hf2, show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    · simp only [lidarGradVec_apply, θ₀, WithLp.ofLp_toLp, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, witnessPulse_apply, Nat.cast_ofNat]
      rw [show Real.pi * (1 - 2 + 1) / 2 = 0 by ring,
        show Real.pi * (1 - 2) / 2 = -(Real.pi / 2) by ring, Real.cos_zero, Real.cos_neg,
        Real.cos_pi_div_two]
      ring
    · simp [lidarGradVec_apply]
  have he0 : (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    have hsub := S.sub_mem (hmem ⟨1, by norm_num⟩) (hmem ⟨0, by norm_num⟩)
    have hsmul := S.smul_mem (2 * Real.pi) hsub
    convert hsmul using 1
    rw [hv1, hv0]
    ext i
    fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [Real.pi_ne_zero]; ring
  have he1 : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    have hsub := S.sub_mem (hmem ⟨2, by norm_num⟩) (hmem ⟨1, by norm_num⟩)
    have hsmul := S.smul_mem (4 : ℝ) hsub
    convert hsmul using 1
    rw [hv2, hv1]
    ext i
    fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have he2 : (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    have hcomb := S.sub_mem
      (S.sub_mem (hmem ⟨0, by norm_num⟩) (S.smul_mem (1 / 4 - 1 / (4 * Real.pi)) he0))
      (S.smul_mem (-(1 / 8 : ℝ)) he1)
    convert hcomb using 1
    rw [hv0]
    ext i
    fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [eq_top_iff]
  intro u _
  have hu : u = u 0 • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      u 1 • (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      u 2 • (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hu]
  exact S.add_mem (S.add_mem (S.smul_mem (u 0) he0) (S.smul_mem (u 1) he1)) (S.smul_mem (u 2) he2)

private def bernoulliBool (q : ℝ) : Measure Bool :=
  let q' := max 0 (min 1 q)
  ENNReal.ofReal q' • Measure.dirac true + ENNReal.ofReal (1 - q') • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBool (q : ℝ) :
    IsProbabilityMeasure (bernoulliBool q) := by
  constructor
  rw [bernoulliBool]
  set q' := max 0 (min 1 q)
  have hq0 : 0 ≤ q' := le_max_left 0 _
  have hq1 : q' ≤ 1 := max_le zero_le_one (min_le_left 1 q)
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hq0 (by linarith)]
  norm_num

private lemma bernoulliBool_singleton_true {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliBool q {true} = ENNReal.ofReal q := by
  rw [bernoulliBool]
  have hq' : max 0 (min 1 q) = q := by rw [min_eq_right hq.2, max_eq_right hq.1]
  simp [hq']

private def witnessGY : (t : ℕ) → (ℕ → Bool) → Bool × Bool
  | 0, z => (true, z 0)
  | t + 1, z =>
    let g := !(witnessGY t z).2
    (g, g && z (t + 1))

private lemma witnessGY_fst_eq_freeRunning (t : ℕ) (z : ℕ → Bool) (u : ℝ) :
    (witnessGY t z).1 =
      freeRunningGating 1 t (fun s : Fin t ↦ witnessGY s.1 z, u) := by
  cases t with
  | zero =>
    rw [witnessGY, freeRunningGating_apply]
    simp
  | succ t =>
    simp only [witnessGY, freeRunningGating_apply]
    cases h : (witnessGY t z).2
    · rw [Bool.not_false, eq_comm, decide_eq_true_eq]
      intro i hi
      have hit : i.1 = t := by omega
      rwa [hit]
    · rw [Bool.not_true, eq_comm, decide_eq_false_iff_not]
      intro hf
      have := hf ⟨t, Nat.lt_succ_self t⟩ (by simp)
      simp [h] at this

private lemma measurable_witnessGY (t : ℕ) : Measurable (witnessGY t) := by
  induction t with
  | zero =>
    exact measurable_const.prodMk (measurable_pi_apply 0)
  | succ t ih =>
    have hg : Measurable (fun z : ℕ → Bool ↦ !(witnessGY t z).2) :=
      (measurable_of_finite _).comp (measurable_snd.comp ih)
    have hand : Measurable (fun z : ℕ → Bool ↦ !(witnessGY t z).2 && z (t + 1)) :=
      (measurable_of_finite (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
        (hg.prodMk (measurable_pi_apply (t + 1)))
    exact hg.prodMk hand

private lemma schemeGatingFreq_pos_of_D_eq_one {K : ℕ} (hK : 0 < K)
    {p : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    (hpIcc : ∀ s : Fin K, p θ₀ s ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ s : Fin K, p θ₀ s < 1) (r : Fin K) :
    0 < schemeGatingFreq K 1 hK p false θ₀ r := by
  rw [schemeGatingFreq_eq K 1 hK p false hpIcc hpLt r]
  set hU := isUnichain_periodTransitionMatrix K 1 hK (p θ₀) false hpIcc hpLt
  set μ := hU.stationary
  have hprob := hU.isProbDist_stationary
  have hw_pos : 0 < bernoulliBlockWeight (p θ₀) (fun _ ↦ false) :=
    bernoulliBlockWeight_false_pos hpLt
  have hterm_nn : ∀ i : Fin 2, 0 ≤ μ i * phaseGatingMean K 1 (p θ₀) false r i := fun i ↦
    mul_nonneg (hprob.nonneg i) (phaseGatingMean_nonneg K 1 hpIcc false r i)
  by_cases hr0 : r.1 = 0
  · have hμ0_pos : 0 < μ 0 := by
      have hstat := congrFun hU.isStationaryMeasure_stationary 0
      rw [Matrix.vecMul_eq_sum, Finset.sum_apply] at hstat
      simp only [Pi.smul_apply, smul_eq_mul] at hstat
      have hP_ge : ∀ i : Fin 2, bernoulliBlockWeight (p θ₀) (fun _ ↦ false) ≤
          periodTransitionMatrix K 1 (p θ₀) false i 0 := fun i ↦ by
        rw [periodTransitionMatrix_apply]
        have hnext : periodNextTimer K 1 false i (fun _ ↦ false) = 0 := by
          ext; rw [periodNextTimer_false]; simp only [Fin.val_zero]; omega
        calc bernoulliBlockWeight (p θ₀) (fun _ ↦ false)
            = if periodNextTimer K 1 false i (fun _ ↦ false) = 0 then
                bernoulliBlockWeight (p θ₀) (fun _ ↦ false) else 0 := by simp [hnext]
          _ ≤ ∑ z : Fin K → Bool,
                if periodNextTimer K 1 false i z = 0 then bernoulliBlockWeight (p θ₀) z else 0 :=
              Finset.single_le_sum (f := fun z ↦
                if periodNextTimer K 1 false i z = 0 then bernoulliBlockWeight (p θ₀) z else 0)
                (fun z _ ↦ by
                  split_ifs
                  · exact bernoulliBlockWeight_nonneg hpIcc z
                  · exact le_rfl) (Finset.mem_univ _)
      have hlb : bernoulliBlockWeight (p θ₀) (fun _ ↦ false) ≤ μ 0 := by
        dsimp only [μ]
        rw [← hstat]
        calc bernoulliBlockWeight (p θ₀) (fun _ ↦ false)
            = (∑ i : Fin 2, μ i) * bernoulliBlockWeight (p θ₀) (fun _ ↦ false) := by
                rw [hprob.sum_eq_one, one_mul]
          _ = ∑ i : Fin 2, μ i * bernoulliBlockWeight (p θ₀) (fun _ ↦ false) :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ i : Fin 2, hU.stationary i * periodTransitionMatrix K 1 (p θ₀) false i 0 :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hP_ge i) (hprob.nonneg i)
      exact hw_pos.trans_le hlb
    have hact0 : periodActiveAt K 1 false 0 r (fun _ ↦ false) = true := by
      rw [periodActiveAt_apply, hr0]; simp
    have hmean0 : bernoulliBlockWeight (p θ₀) (fun _ ↦ false) ≤
        phaseGatingMean K 1 (p θ₀) false r 0 := by
      rw [phaseGatingMean_apply]
      calc bernoulliBlockWeight (p θ₀) (fun _ ↦ false)
          = bernoulliBlockWeight (p θ₀) (fun _ ↦ false) *
              boolVal (periodActiveAt K 1 false 0 r (fun _ ↦ false)) := by simp [hact0]
        _ ≤ ∑ z : Fin K → Bool, bernoulliBlockWeight (p θ₀) z *
              boolVal (periodActiveAt K 1 false 0 r z) :=
            Finset.single_le_sum (f := fun z ↦ bernoulliBlockWeight (p θ₀) z *
                boolVal (periodActiveAt K 1 false 0 r z))
              (fun z _ ↦ mul_nonneg (bernoulliBlockWeight_nonneg hpIcc z) (boolVal_nonneg _))
              (Finset.mem_univ _)
    have h0_pos : 0 < μ 0 * phaseGatingMean K 1 (p θ₀) false r 0 :=
      mul_pos hμ0_pos (hw_pos.trans_le hmean0)
    exact h0_pos.trans_le (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ 0))
  · have hmean_ge : ∀ i : Fin 2, bernoulliBlockWeight (p θ₀) (fun _ ↦ false) ≤
        phaseGatingMean K 1 (p θ₀) false r i := fun i ↦ by
      rw [phaseGatingMean_apply]
      have hact : periodActiveAt K 1 false i r (fun _ ↦ false) = true := by
        rw [periodActiveAt_apply]
        have hfn : (fun m ↦ if _h : m < K then (false : Bool) else false) = fun _ ↦ false := by
          funext m; split_ifs <;> rfl
        rw [hfn, periodSim_false]
        have hsub : i.1 - r.1 = 0 := by omega
        simp [hsub]
      calc bernoulliBlockWeight (p θ₀) (fun _ ↦ false)
          = bernoulliBlockWeight (p θ₀) (fun _ ↦ false) *
              boolVal (periodActiveAt K 1 false i r (fun _ ↦ false)) := by simp [hact]
        _ ≤ ∑ z : Fin K → Bool, bernoulliBlockWeight (p θ₀) z *
              boolVal (periodActiveAt K 1 false i r z) :=
            Finset.single_le_sum (f := fun z ↦ bernoulliBlockWeight (p θ₀) z *
                boolVal (periodActiveAt K 1 false i r z))
              (fun z _ ↦ mul_nonneg (bernoulliBlockWeight_nonneg hpIcc z) (boolVal_nonneg _))
              (Finset.mem_univ _)
    calc (0 : ℝ) < bernoulliBlockWeight (p θ₀) (fun _ ↦ false) := hw_pos
      _ = (∑ i : Fin 2, μ i) * bernoulliBlockWeight (p θ₀) (fun _ ↦ false) := by
            rw [hprob.sum_eq_one, one_mul]
      _ = ∑ i : Fin 2, μ i * bernoulliBlockWeight (p θ₀) (fun _ ↦ false) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin 2, μ i * phaseGatingMean K 1 (p θ₀) false r i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmean_ge i) (hprob.nonneg i)

/-- **Intended-Domain Non-Vacuity Witness**: There exists a genuine non-degenerate `d = 3`,
`K = 4`, `D = 1` single-photon lidar DED process on the product probability space
`Ω = (ℕ → Bool) × (ℕ → ℝ)` under free-running gating (`freeRunningGating 1`) with smooth
periodic pulse `witnessPulse`, true parameter `θ₀ = (1, 1, 1/2)` in the interior of the compact
box `Θ = [1/2, 2] × [1/2, 7/2] × [1/4, 1]`, satisfying `IsDEDProcess` and `HasLidarAssumptions`
jointly, with strictly positive limiting gating frequencies `γ θ₀ r > 0` for all `r : Fin 4` and
positive-definite Fisher information rate matrix `I₀`. -/
theorem exists_lidar_ded_joint_witness :
    let hK : 0 < 4 := by norm_num
    let Θ := lidarThetaBox (1 / 2) 2 (1 / 2) (7 / 2) (1 / 4) 1
    let θ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1 / 2]
    let p : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun θ r ↦ lidarProb witnessPulse θ r.1
    ∃ (P : EuclideanSpace ℝ (Fin 3) → Measure ((ℕ → Bool) × (ℕ → ℝ)))
      (Z G Y : ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → Bool)
      (U : ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → ℝ)
      (γ : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ),
      IsDEDProcess 4 1 hK Θ p P Z G Y U (freeRunningGating 1) γ ∧
      HasLidarAssumptions witnessPulse 4 (1 / 2) 2 (1 / 2) (7 / 2) (1 / 4) 1 p γ θ₀ ∧
      (∀ r : Fin 4, 0 < γ θ₀ r) ∧
      (fisherInfoRate 4 p (fun θ r ↦ lidarRate witnessPulse θ r.1) (γ θ₀) θ₀).PosDef := by
  intro hK Θ θ₀ p
  let _ : ∀ q : ℝ, IsProbabilityMeasure (bernoulliBool q) := isProbabilityMeasure_bernoulliBool
  let _ : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let μZ : EuclideanSpace ℝ (Fin 3) → Measure (ℕ → Bool) := fun θ ↦
    Measure.infinitePi (fun t : ℕ ↦ bernoulliBool (p θ ⟨t % 4, Nat.mod_lt t hK⟩))
  let μU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
  let P : EuclideanSpace ℝ (Fin 3) → Measure ((ℕ → Bool) × (ℕ → ℝ)) := fun θ ↦ (μZ θ).prod μU
  let Z : ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → Bool := fun t ω ↦ ω.1 t
  let G : ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → Bool := fun t ω ↦ (witnessGY t ω.1).1
  let Y : ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → Bool := fun t ω ↦ (witnessGY t ω.1).2
  let U : ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.2 t
  let γ : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := schemeGatingFreq 4 1 hK p false
  have hp_pos_lt : ∀ θ ∈ Θ, ∀ r : Fin 4, p θ r ∈ Set.Icc (0 : ℝ) 1 ∧ p θ r < 1 := by
    intro θ hθ r
    obtain ⟨ha, _hτ, hb⟩ := mem_lidarThetaBox_iff.mp hθ
    have hbp_nn : 0 ≤ binnedPulse witnessPulse (θ 1) r.1 :=
      binnedPulse_nonneg witnessPulse_nonneg (θ 1) r.1
    have hlam_pos : 0 < lidarRate witnessPulse θ r.1 := by
      rw [lidarRate_apply]; nlinarith [ha.1, hb.1]
    have hexp_pos : 0 < Real.exp (-lidarRate witnessPulse θ r.1) := Real.exp_pos _
    have hexp_lt : Real.exp (-lidarRate witnessPulse θ r.1) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
    change lidarProb witnessPulse θ r.1 ∈ Set.Icc (0 : ℝ) 1 ∧ lidarProb witnessPulse θ r.1 < 1
    rw [lidarProb_apply]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hP_prob : ∀ θ, IsProbabilityMeasure (P θ) := fun θ ↦ by
    dsimp only [P, μZ, μU]
    infer_instance
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hG_meas : ∀ t, Measurable (G t) := fun t ↦
    measurable_fst.comp ((measurable_witnessGY t).comp measurable_fst)
  have hY_meas : ∀ t, Measurable (Y t) := fun t ↦
    measurable_snd.comp ((measurable_witnessGY t).comp measurable_fst)
  have hU_meas : ∀ t, Measurable (U t) := fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hDED : IsDEDProcess 4 1 hK Θ p P Z G Y U (freeRunningGating 1) γ := by
    refine isDEDProcess_freeRunningGating 4 1 hK Θ p P Z G Y U
      (fun θ _ ↦ hP_prob θ)
      (fun θ hθ r ↦ (hp_pos_lt θ hθ r).1)
      (fun θ hθ r ↦ (hp_pos_lt θ hθ r).2)
      hZ_meas hG_meas hY_meas hU_meas ?_ ?_ ?_
    · intro θ hθ
      have hind_Z0 : iIndepFun (fun t (z : ℕ → Bool) ↦ z t) (μZ θ) := by
        let _ : ∀ t : ℕ, IsProbabilityMeasure (bernoulliBool (p θ ⟨t % 4, Nat.mod_lt t hK⟩)) :=
          fun t ↦ isProbabilityMeasure_bernoulliBool _
        exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
      refine ⟨?_, fun t ↦ ?_⟩
      · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets hsets
        have hpre : (⋂ i ∈ S, Z i ⁻¹' sets i) =
            (⋂ i ∈ S, (fun z : ℕ → Bool ↦ z i) ⁻¹' sets i) ×ˢ (Set.univ : Set (ℕ → ℝ)) := by
          ext ⟨z, u⟩; simp [Z]
        rw [hpre, Measure.prod_prod, measure_univ, mul_one,
          (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_Z0) S hsets]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hpre_i : Z i ⁻¹' sets i = ((fun z : ℕ → Bool ↦ z i) ⁻¹' sets i) ×ˢ Set.univ := by
          ext ⟨z, u⟩; simp [Z]
        rw [hpre_i, Measure.prod_prod, measure_univ, mul_one]
      · have hset : {ω : (ℕ → Bool) × (ℕ → ℝ) | Z t ω = true} =
            ((fun z : ℕ → Bool ↦ z t) ⁻¹' ({true} : Set Bool)) ×ˢ Set.univ := by
          ext ⟨z, u⟩; simp [Z]
        rw [hset, Measure.prod_prod, measure_univ, mul_one]
        let _ : ∀ s : ℕ, IsProbabilityMeasure (bernoulliBool (p θ ⟨s % 4, Nat.mod_lt s hK⟩)) :=
          fun s ↦ isProbabilityMeasure_bernoulliBool _
        have hmap : (μZ θ).map (fun z : ℕ → Bool ↦ z t) =
            bernoulliBool (p θ ⟨t % 4, Nat.mod_lt t hK⟩) := Measure.infinitePi_map_eval _ t
        have hval : μZ θ ((fun z : ℕ → Bool ↦ z t) ⁻¹' {true}) =
            ((μZ θ).map (fun z : ℕ → Bool ↦ z t)) {true} :=
          (Measure.map_apply (measurable_pi_apply t) (MeasurableSet.singleton true)).symm
        rw [hval, hmap, bernoulliBool_singleton_true (hp_pos_lt θ hθ _).1]
    · intro θ _ t
      exact ae_of_all _ fun ω ↦ by
        cases t with
        | zero => simp [G, Y, Z, witnessGY]
        | succ t => simp [G, Y, Z, witnessGY]
    · intro θ _ t
      let _ := hP_prob θ
      have hU_law : HasLaw (U t) (uniformMeasure 0 1) (P θ) := by
        refine ⟨(hU_meas t).aemeasurable, ?_⟩
        have hcomp : U t = (fun u : ℕ → ℝ ↦ u t) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact Measure.infinitePi_map_eval _ t
      have hind_snd_fst : IndepFun (Prod.snd : (ℕ → Bool) × (ℕ → ℝ) → ℕ → ℝ)
          (Prod.fst : (ℕ → Bool) × (ℕ → ℝ) → ℕ → Bool) (P θ) := by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
          measurable_fst.aemeasurable]
        rw [Measure.map_snd_prod, Measure.map_fst_prod, measure_univ, measure_univ,
          one_smul, one_smul]
        exact Measure.prod_swap
      have hhist_meas : Measurable (fun z : ℕ → Bool ↦
          (fun s : ℕ ↦ z s, fun s : Fin t ↦ witnessGY s.1 z)) :=
        measurable_id.prodMk (measurable_pi_iff.mpr fun s ↦ measurable_witnessGY s.1)
      have hU_indep : IndepFun (U t)
          (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) :=
        hind_snd_fst.comp (measurable_pi_apply t) hhist_meas
      exact ⟨hU_law, hU_indep, ae_of_all _ fun ω ↦ witnessGY_fst_eq_freeRunning t ω.1 (ω.2 t)⟩
  have hθ₀_int : θ₀ ∈ interior Θ := by
    rw [mem_interior_lidarThetaBox_iff]
    simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hθ₀_mem : θ₀ ∈ Θ := interior_subset hθ₀_int
  have hγ_pos : ∀ r : Fin 4, 0 < γ θ₀ r := fun r ↦
    schemeGatingFreq_pos_of_D_eq_one hK (fun s ↦ (hp_pos_lt θ₀ hθ₀_mem s).1)
      (fun s ↦ (hp_pos_lt θ₀ hθ₀_mem s).2) r
  have hLidar : HasLidarAssumptions witnessPulse 4 (1 / 2) 2 (1 / 2) (7 / 2) (1 / 4) 1 p γ θ₀ := by
    rw [hasLidarAssumptions_iff]
    refine ⟨hK, witnessPulse_periodic, witnessPulse_nonneg, integral_witnessPulse_eq_one,
      witnessPulse_contDiff, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, hθ₀_int, fun _ _ _ ↦ rfl,
      fun r ↦ schemeGatingFreq_mem_Icc 4 1 hK p false (fun s ↦ (hp_pos_lt θ₀ hθ₀_mem s).1)
        (fun s ↦ (hp_pos_lt θ₀ hθ₀_mem s).2) r,
      fun θ hθ heq ↦ witnessPulse_identifiable hθ hθ₀_mem fun r ↦ heq r (hγ_pos r), ?_⟩
    have hset_eq : {r : Fin 4 | 0 < γ θ₀ r} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hγ_pos
    rw [hset_eq]
    exact witnessPulse_span_eq_top
  exact ⟨P, Z, G, Y, U, γ, hDED, hLidar, hγ_pos, cor_lidar_fisher_posDef hLidar⟩

end JointWitness

end Papers.arxiv_2605_23210

end
