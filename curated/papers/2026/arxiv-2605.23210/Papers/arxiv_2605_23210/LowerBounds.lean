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

public import PaperLib.Statistics.Asymptotic.HajekConvolution.BowlShaped
public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import PaperLib.Statistics.Asymptotic.HajekConvolution.LocalMinimax
public import Papers.arxiv_2605_23210.AsymptoticLAN

import PaperLib.Statistics.Asymptotic.HajekConvolution.Basic
import PaperLib.Statistics.Asymptotic.HajekConvolution.Convolution
import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Asymptotic Estimation Lower Bounds for DED Processes

Formalizes Section 3.2 of Jorgensen and Johnson (`arXiv:2605.23210v1`, `main.tex` L441–542):

* Regular estimators (`IsRegularEstimator`, `def:regular_estimator`) and equivalence with global
  local regularity (`isRegularEstimator_iff_isLocallyRegularEstimator`).
* Hájek convolution theorem (`ded_hajek_convolution`, `thm:hajek_convolution`).
* Hájek truncated and untruncated risk lower bounds and attainment (`ded_hajek_lower_bound_min`,
  `ded_hajek_lower_bound_forall`, `ded_hajek_lower_bound`, `ded_hajek_lower_bound_lintegral`,
  `ded_hajek_lower_bound_attainment`, `cor:hajek_lower_bound`).
* Bowl-shaped losses and local asymptotic minimax theorem (`ded_local_asymptotic_minimax_min`,
  `ded_local_asymptotic_minimax_min_tendsto`, `ded_local_asymptotic_minimax`,
  `ded_local_asymptotic_minimax_sq_trace`, `ded_local_asymptotic_minimax_sq_trace_liminf`,
  `ded_local_asymptotic_minimax_sq_trace_real`, `thm:local_asymptotic_minimax`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Regular Estimators & Hájek Convolution (`def:regular_estimator`) -/

section HajekConvolution

/-- A sequence of estimators `T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀`
is **regular** at `θ₀` with limiting law `M` if there exists `δ > 0` such that for all local
perturbations `‖h‖ < δ`, `√T • (T_hat T - θ₀ - (√T)⁻¹ • h)` converges in distribution to `M`
under `θ₀ + (√T)⁻¹ • h` (`def:regular_estimator`). -/
def IsRegularEstimator {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    (Θ : Set (EuclideanSpace ℝ I₀)) (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (G Y : ℕ → Ω → Bool) (θ₀ : EuclideanSpace ℝ I₀)
    [∀ T θ, IsProbabilityMeasure (safeLaw Θ P G Y θ₀ T θ)]
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    (M : Measure (EuclideanSpace ℝ I₀)) [IsProbabilityMeasure M] : Prop :=
  ∃ δ > 0, ∀ h : EuclideanSpace ℝ I₀, ‖h‖ < δ →
    TendstoInDistribution
      (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (T_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)) M

/-- Definitional equality for `IsRegularEstimator`. -/
theorem isRegularEstimator_def {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    (Θ : Set (EuclideanSpace ℝ I₀)) (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (G Y : ℕ → Ω → Bool) (θ₀ : EuclideanSpace ℝ I₀)
    [∀ T θ, IsProbabilityMeasure (safeLaw Θ P G Y θ₀ T θ)]
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    (M : Measure (EuclideanSpace ℝ I₀)) [IsProbabilityMeasure M] :
    IsRegularEstimator Θ P G Y θ₀ T_hat M =
      (∃ δ > 0, ∀ h : EuclideanSpace ℝ I₀, ‖h‖ < δ →
        TendstoInDistribution
          (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (T_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
          atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
          (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)) M) := by rfl

/-- Characterization of `IsRegularEstimator`. -/
@[simp, grind =]
theorem isRegularEstimator_iff {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    (Θ : Set (EuclideanSpace ℝ I₀)) (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (G Y : ℕ → Ω → Bool) (θ₀ : EuclideanSpace ℝ I₀)
    [∀ T θ, IsProbabilityMeasure (safeLaw Θ P G Y θ₀ T θ)]
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    (M : Measure (EuclideanSpace ℝ I₀)) [IsProbabilityMeasure M] :
    IsRegularEstimator Θ P G Y θ₀ T_hat M ↔
      ∃ δ > 0, ∀ h : EuclideanSpace ℝ I₀, ‖h‖ < δ →
        TendstoInDistribution
          (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (T_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
          atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
          (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)) M := Iff.rfl

private lemma tendsto_id_dir {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (θ₀ h : EuclideanSpace ℝ I₀) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) • ((θ₀ + (Real.sqrt (n : ℝ))⁻¹ • h) - θ₀))
      atTop (𝓝 ((1 : Matrix I₀ I₀ ℝ).toEuclideanLin h)) := by
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hid : (1 : Matrix I₀ I₀ ℝ).toEuclideanLin h = h := by
    ext i; simp [Matrix.toEuclideanLin]
  dsimp only
  rw [hid, add_sub_cancel_left, smul_inv_smul₀ hr.ne']

/-- Ball regularity in `IsRegularEstimator` (`def:regular_estimator`) is equivalent to global
`ProbabilityTheory.IsLocallyRegularEstimator` along `atTop`. -/
theorem isRegularEstimator_iff_isLocallyRegularEstimator {I₀ Ω : Type*} [Fintype I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    (M : Measure (EuclideanSpace ℝ I₀)) [IsProbabilityMeasure M] :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    IsRegularEstimator Θ P G Y θ₀ T_hat M ↔
      IsLocallyRegularEstimator atTop (safeLaw Θ P G Y θ₀) θ₀
        (fun T : ℕ ↦ Real.sqrt (T : ℝ)) id T_hat M := by
  classical
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hsub (h : EuclideanSpace ℝ I₀) :
      (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (T_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h)) =
        fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (T_hat T x - (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)) := by
    ext T x i; simp [sub_sub]
  refine ⟨fun hreg ↦ ?_, fun hloc ↦ ⟨1, one_pos, fun h _ ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := hreg
    refine isLocallyRegularEstimator_of_ball (ded_hasLAN hDED hAss) hAss.fisherInfoRate_posDef
      (tendsto_id_dir θ₀) (fun _ _ ↦ (measurable_of_finite _).aemeasurable) hδ
      fun h hh ↦ ?_
    have h1 := hball h hh
    dsimp only [id_eq]
    rwa [← hsub h]
  · have h1 := hloc h
    dsimp only [id_eq] at h1
    rwa [hsub h]

/-- **Hájek Convolution Theorem (`thm:hajek_convolution`, `main.tex` L459–467)**:
If `(T_hat T)` is regular at `θ₀` with limit law `M`, then there exists a unique Borel
probability measure `ν` on `EuclideanSpace ℝ I₀` such that `M = N(0, I₀⁻¹) * ν`. -/
theorem ded_hajek_convolution {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    {M : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure M]
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat M) :
    ∃! ν : Measure (EuclideanSpace ℝ I₀),
      IsProbabilityMeasure ν ∧
      M = (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹).conv ν := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hloc : IsLocallyRegularEstimator atTop (safeLaw Θ P G Y θ₀) θ₀
      (fun T : ℕ ↦ Real.sqrt (T : ℝ)) id T_hat M :=
    (isRegularEstimator_iff_isLocallyRegularEstimator hDED hAss T_hat M).mp hReg
  have hlan : ProbabilityTheory.HasLAN atTop (safeLaw Θ P G Y θ₀) θ₀
      (fun t : ℕ ↦ Real.sqrt (t : ℝ)) (fun t ↦ dedNormalizedScore K t hK p lam θ₀)
      (fun t h ↦ dedLLR Θ P G Y θ₀ t (θ₀ + (Real.sqrt t)⁻¹ • h) θ₀)
      (fisherInfoRate K p lam (γ θ₀) θ₀) := ded_hasLAN hDED hAss
  obtain ⟨ν, ⟨hν_prob, hconv, -⟩, -⟩ := existsUnique_hajek_convolution
    (ψ := id) (J := (1 : Matrix I₀ I₀ ℝ)) hlan
    hAss.fisherInfoRate_posDef (tendsto_id_dir θ₀) hloc
  have hcov : (1 : Matrix I₀ I₀ ℝ) * (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ *
      (1 : Matrix I₀ I₀ ℝ).transpose = (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  rw [hcov] at hconv
  refine ⟨ν, ⟨hν_prob, hconv⟩, fun ν' ⟨hν'_prob, hconv'⟩ ↦ ?_⟩
  let _ := hν_prob
  let _ := hν'_prob
  exact conv_multivariateGaussian_injective (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹
    (hconv'.symm.trans hconv)

end HajekConvolution

/-! ### 2. Hájek Risk Lower Bounds and Attainment (`cor:hajek_lower_bound`) -/

section HajekLowerBound

private noncomputable def truncSqNormBCF {I₀ : Type*} [Fintype I₀] {b : ℝ} (hb : 0 ≤ b) :
    EuclideanSpace ℝ I₀ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min b (‖z‖ ^ 2))
    (continuous_const.min (continuous_norm.pow 2)) b fun z ↦ by
      rw [Real.norm_of_nonneg (le_min hb (sq_nonneg _))]; exact min_le_left _ _

@[simp] private lemma truncSqNormBCF_apply {I₀ : Type*} [Fintype I₀] {b : ℝ} (hb : 0 ≤ b)
    (z : EuclideanSpace ℝ I₀) :
    truncSqNormBCF hb z = min b (‖z‖ ^ 2) := rfl

private lemma integral_min_sq_conv_ge {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {S : Matrix I₀ I₀ ℝ} (hS : S.PosSemidef) (ν : Measure (EuclideanSpace ℝ I₀))
    [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 ≤ b) :
    ∫ z, min b (‖z‖ ^ 2) ∂(multivariateGaussian 0 S) ≤
      ∫ z, min b (‖z‖ ^ 2) ∂((multivariateGaussian 0 S).conv ν) := by
  let γ := multivariateGaussian 0 S
  have hint : Integrable (fun p : EuclideanSpace ℝ I₀ × EuclideanSpace ℝ I₀ ↦
      min b (‖p.1 + p.2‖ ^ 2)) (γ.prod ν) :=
    Integrable.of_bound
      ((continuous_const.min ((continuous_norm.pow 2).comp continuous_add)).aestronglyMeasurable) b
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (le_min hb (sq_nonneg _))]; exact min_le_left _ _)
  have hmeas_sum : AEStronglyMeasurable (fun z : EuclideanSpace ℝ I₀ ↦ min b (‖z‖ ^ 2))
      (Measure.map (fun x : EuclideanSpace ℝ I₀ × EuclideanSpace ℝ I₀ ↦ x.1 + x.2)
        (γ.prod ν)) :=
    (continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable
  rw [Measure.conv, integral_map continuous_add.measurable.aemeasurable hmeas_sum,
    integral_prod_symm _ hint]
  calc ∫ z, min b (‖z‖ ^ 2) ∂γ
      = ∫ _ : EuclideanSpace ℝ I₀, (∫ z, min b (‖z‖ ^ 2) ∂γ) ∂ν := by simp [integral_const]
    _ ≤ ∫ y, (∫ z, min b (‖z + y‖ ^ 2) ∂γ) ∂ν := by
        refine integral_mono (integrable_const _) hint.integral_prod_right fun y ↦ ?_
        have hand := (isBowlShaped_sq_norm
          (E := EuclideanSpace ℝ I₀)).le_integral_sub_of_multivariateGaussian hb 0 (-y) hS
        refine hand.trans_eq (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
        dsimp only
        rw [show -y - z = -(z + y) by abel, norm_neg]

private lemma tendsto_integral_min_sq_gaussian {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {S : Matrix I₀ I₀ ℝ} (hS : S.PosSemidef) :
    Tendsto (fun b : ℝ ↦ ∫ z, min b (‖z‖ ^ 2) ∂(multivariateGaussian 0 S))
      atTop (𝓝 (Matrix.trace S)) := by
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ ‖z‖ ^ 2)
      (multivariateGaussian 0 S) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (IsGaussian.memLp_id _ 2 (by simp))
  have hlim_nat : Tendsto (fun k : ℕ ↦
      ∫ z, min (k : ℝ) (‖z‖ ^ 2) ∂(multivariateGaussian 0 S)) atTop (𝓝 (Matrix.trace S)) := by
    rw [← integral_sq_norm_multivariateGaussian hS]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖z‖ ^ 2)
      (fun _ ↦ (continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable)
      hint_sq (fun k ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (sq_nonneg _))]
        exact min_le_right _ _)
      (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ ^ 2)
        exact (eventually_ge_atTop N).mono fun k hk ↦
          (min_eq_right (hN.trans (by exact_mod_cast hk))).symm))
  have hfloor : Tendsto (fun b : ℝ ↦
      ∫ z, min ((⌊b⌋₊ : ℕ) : ℝ) (‖z‖ ^ 2) ∂(multivariateGaussian 0 S))
      atTop (𝓝 (Matrix.trace S)) :=
    hlim_nat.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ hb ↦ Nat.le_floor hb⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfloor tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hint_f : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ min ((⌊b⌋₊ : ℕ) : ℝ) (‖z‖ ^ 2))
        (multivariateGaussian 0 S) :=
      Integrable.of_bound (continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable
        (⌊b⌋₊ : ℝ) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (sq_nonneg _))]
          exact min_le_left _ _)
    have hint_b : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ min b (‖z‖ ^ 2))
        (multivariateGaussian 0 S) :=
      Integrable.of_bound (continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable
        b (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (le_min hb (sq_nonneg _))]; exact min_le_left _ _)
    exact integral_mono hint_f hint_b fun z ↦ min_le_min (Nat.floor_le hb) le_rfl
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hint_b : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ min b (‖z‖ ^ 2))
        (multivariateGaussian 0 S) :=
      Integrable.of_bound (continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable
        b (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (le_min hb (sq_nonneg _))]; exact min_le_left _ _)
    rw [← integral_sq_norm_multivariateGaussian hS]
    exact integral_mono hint_b hint_sq fun _ ↦ min_le_right _ _

private lemma scaled_sq_norm_eq {I₀ : Type*} [Fintype I₀] (T : ℕ)
    (v : EuclideanSpace ℝ I₀) :
    ‖Real.sqrt (T : ℝ) • v‖ ^ 2 = (T : ℝ) * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg T)]

private lemma tendsto_integral_min_sq_of_regular {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    {M : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure M]
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat M)
    {b : ℝ} (hb : 0 ≤ b) :
    let _ := hDED.isProbabilityMeasure hAss.theta0_mem
    let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ T (P θ₀)
        (hDED.isProbabilityMeasure hAss.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y
    Tendsto (fun T : ℕ ↦
        ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y))
      atTop (𝓝 (∫ z, min b (‖z‖ ^ 2) ∂M)) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  obtain ⟨δ, hδ, hball⟩ := hReg
  have h0 : TendstoInDistribution (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (T_hat T x - θ₀)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) M := by
    have hball0 := hball 0 (by simpa using hδ)
    have heq_m (T : ℕ) : finiteHorizonLaw T (P θ₀) G Y =
        safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • (0 : EuclideanSpace ℝ I₀)) := by
      rw [smul_zero, add_zero, safeLaw_base Θ P G Y hAss.theta0_mem]
    have heq_fn (T : ℕ) :
        (fun x ↦ Real.sqrt (T : ℝ) • (T_hat T x - θ₀)) =
          fun x ↦ Real.sqrt (T : ℝ) •
            (T_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • (0 : EuclideanSpace ℝ I₀)) := by
      ext x i; simp
    exact ⟨fun T ↦ by rw [heq_m T, heq_fn T]; exact hball0.forall_aemeasurable T,
      hball0.aemeasurable_limit,
      hball0.tendsto.congr fun T ↦ ProbabilityMeasure.toMeasure_injective (by
        dsimp only [ProbabilityMeasure.coe_mk]
        rw [heq_m T, heq_fn T])⟩
  have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h0.forall_aemeasurable aemeasurable_id).mp h0 (truncSqNormBCF hb)
  refine hconv.congr fun T ↦ ?_
  dsimp only [truncSqNormBCF_apply]
  simp_rw [scaled_sq_norm_eq]

/-- Fixed-truncation Hájek lower bound (`cor:hajek_lower_bound`, `main.tex` L471–482). -/
theorem ded_hajek_lower_bound_min {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    {M : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure M]
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat M)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ z, min b (‖z‖ ^ 2) ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ≤
      Filter.liminf (fun T : ℕ ↦
        ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  obtain ⟨ν, ⟨hν_prob, hM⟩, -⟩ := ded_hajek_convolution hDED hAss hReg
  let _ := hν_prob
  have hlim := tendsto_integral_min_sq_of_regular hDED hAss hReg hb
  rw [hlim.liminf_eq, hM]
  exact integral_min_sq_conv_ge hAss.fisherInfoRate_posDef.inv.posSemidef ν hb

/-- Explicit `ε`-`b₀` limit form of the Hájek risk lower bound (`eq:hajek_risk_lower_bound`):
for every `ε > 0`, eventually in `b ≥ 0`,
`Tr(I₀⁻¹) - ε ≤ liminf_{T → ∞} E_{θ₀}[min b (T ‖T_hat T - θ₀‖^2)]`. -/
theorem ded_hajek_lower_bound_forall {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    {M : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure M]
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ ≥ 0, ∀ b ≥ b₀,
      Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ - ε ≤
        Filter.liminf (fun T : ℕ ↦
          ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop := by
  have hlim := tendsto_integral_min_sq_gaussian hAss.fisherInfoRate_posDef.inv.posSemidef
  have hlim' := (tendsto_order.1 hlim).1 (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ - ε)
    (sub_lt_self _ hε)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp hlim'
  refine ⟨max b₁ 0, le_max_right _ _, fun b hb ↦ ?_⟩
  have hb_nonneg : 0 ≤ b := (le_max_right b₁ 0).trans hb
  exact (hb₁ b ((le_max_left b₁ 0).trans hb)).le.trans
    (ded_hajek_lower_bound_min hDED hAss hReg hb_nonneg)

/-- **Hájek Lower Bound Corollary (`cor:hajek_lower_bound`, `eq:hajek_risk_lower_bound`)**:
either the truncated asymptotic risk diverges to `+∞` as `b → ∞`, or its supremum over `b ≥ 0`
is at least `Tr(I₀⁻¹)`. -/
theorem ded_hajek_lower_bound {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    {M : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure M]
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat M) :
    let g : ℝ → ℝ := fun b ↦ Filter.liminf (fun T : ℕ ↦
      ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop
    Tendsto g atTop atTop ∨ Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ ≤ ⨆ b : ℝ, g b := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  intro g
  by_cases hbdd : BddAbove (Set.range g)
  · right
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨b₀, _, hb₀⟩ := ded_hajek_lower_bound_forall hDED hAss hReg hε
    linarith [hb₀ b₀ le_rfl, le_ciSup hbdd b₀]
  · left
    have hg_mono : Monotone g := fun b₁ b₂ hb ↦ by
      dsimp only [g]
      refine liminf_le_liminf (Eventually.of_forall fun T ↦
          integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦ min_le_min hb le_rfl)
        (Filter.isBoundedUnder_of ⟨min b₁ 0, fun T ↦ ?_⟩)
        (Filter.isCoboundedUnder_ge_of_le atTop (x := b₂) fun T ↦ ?_)
      · calc min b₁ 0
            = ∫ _ : Fin T → Bool × Bool, min b₁ 0 ∂(finiteHorizonLaw T (P θ₀) G Y) := by simp
          _ ≤ ∫ x, min b₁ ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2)
              ∂(finiteHorizonLaw T (P θ₀) G Y) :=
            integral_mono (integrable_const _) Integrable.of_finite fun x ↦
              min_le_min le_rfl (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      · calc ∫ x, min b₂ ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2)
              ∂(finiteHorizonLaw T (P θ₀) G Y)
            ≤ ∫ _ : Fin T → Bool × Bool, b₂ ∂(finiteHorizonLaw T (P θ₀) G Y) :=
            integral_mono Integrable.of_finite (integrable_const _) fun _ ↦ min_le_left _ _
          _ = b₂ := by simp
    rw [tendsto_atTop_atTop]
    intro C
    have hnot : ¬ ∀ b : ℝ, g b ≤ C := fun hall ↦ hbdd ⟨C, Set.forall_mem_range.mpr hall⟩
    push Not at hnot
    obtain ⟨b₀, hb₀⟩ := hnot
    exact ⟨b₀, fun b hb ↦ hb₀.le.trans (hg_mono hb)⟩

/-- Untruncated `ℝ≥0∞` Hájek risk lower bound (`main.tex` L530–538). -/
theorem ded_hajek_lower_bound_lintegral {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    {M : Measure (EuclideanSpace ℝ I₀)} [IsProbabilityMeasure M]
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat M) :
    ENNReal.ofReal (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ≤
      Filter.liminf (fun T : ℕ ↦
        ∫⁻ x, ENNReal.ofReal ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2)
          ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let γ_lim := multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹
  have hsup : ENNReal.ofReal (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) =
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂γ_lim := by
    rw [← integral_sq_norm_multivariateGaussian hAss.fisherInfoRate_posDef.inv.posSemidef]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
        (IsGaussian.memLp_id _ 2 (by simp))) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hmono_b : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂γ_lim =
      ⨆ k : ℕ, ∫⁻ z, ENNReal.ofReal (min (k : ℝ) (‖z‖ ^ 2)) ∂γ_lim := by
    rw [← lintegral_iSup (f := fun k (z : EuclideanSpace ℝ I₀) ↦
        ENNReal.ofReal (min (k : ℝ) (‖z‖ ^ 2)))
      (fun k ↦ (continuous_const.min (continuous_norm.pow 2)).measurable.ennreal_ofReal)
      (fun _ _ hk z ↦ ENNReal.ofReal_le_ofReal (min_le_min (Nat.cast_le.mpr hk) le_rfl))]
    refine lintegral_congr fun z ↦ le_antisymm ?_ (iSup_le fun _ ↦
      ENNReal.ofReal_le_ofReal (min_le_right _ _))
    obtain ⟨k, hk⟩ := exists_nat_ge (‖z‖ ^ 2)
    exact le_iSup_of_le k (by rw [min_eq_right hk])
  rw [hsup, hmono_b]
  refine iSup_le fun k ↦ ?_
  have hint_k : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ min (k : ℝ) (‖z‖ ^ 2)) γ_lim :=
    Integrable.of_bound (continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable
      k (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (sq_nonneg _))]; exact min_le_left _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_k
    (ae_of_all _ fun _ ↦ le_min (Nat.cast_nonneg _) (sq_nonneg _))]
  have hge := ded_hajek_lower_bound_min hDED hAss hReg (Nat.cast_nonneg k)
  by_cases htop : Filter.liminf (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2)
        ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop = ⊤
  · rw [htop]; exact le_top
  refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hev : ∀ᶠ T : ℕ in atTop,
      ∫ z, min (k : ℝ) (‖z‖ ^ 2) ∂γ_lim - ε <
        ∫ x, min (k : ℝ) ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y) :=
    Filter.eventually_lt_of_lt_liminf (by linarith)
      (Filter.isBoundedUnder_of ⟨0, fun T ↦ integral_nonneg fun _ ↦
        le_min (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))⟩)
  have hlim_enn : ENNReal.ofReal (∫ z, min (k : ℝ) (‖z‖ ^ 2) ∂γ_lim - ε) ≤
      Filter.liminf (fun T : ℕ ↦
        ∫⁻ x, ENNReal.ofReal ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2)
          ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop := by
    refine Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top)
      (hev.mono fun T hT ↦ ?_)
    refine (ENNReal.ofReal_le_ofReal hT.le).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun _ ↦
      le_min (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
  linarith [(ENNReal.ofReal_le_iff_le_toReal htop).mp hlim_enn]

/-- **Attainment of the Hájek lower bound (`cor:hajek_lower_bound`, `main.tex` L481–482)**:
when `T_hat` is regular with optimal Gaussian limit law `N(0, I₀⁻¹)`, the truncated risk
converges at each `b ≥ 0` and attains `Tr(I₀⁻¹)` as `b → ∞`. -/
theorem ded_hajek_lower_bound_attainment {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hReg : let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
      IsRegularEstimator Θ P G Y θ₀ T_hat
        (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)) :
    (∀ b : ℝ, 0 ≤ b →
      Tendsto (fun T : ℕ ↦
          ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y))
        atTop (𝓝 (∫ z, min b (‖z‖ ^ 2)
          ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)))) ∧
    Tendsto (fun b : ℝ ↦ Filter.liminf (fun T : ℕ ↦
        ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop)
      atTop (𝓝 (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)) := by
  have hpt : ∀ b : ℝ, 0 ≤ b →
      Tendsto (fun T : ℕ ↦
          ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y))
        atTop (𝓝 (∫ z, min b (‖z‖ ^ 2)
          ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹))) :=
    fun _ hb ↦ tendsto_integral_min_sq_of_regular hDED hAss hReg hb
  refine ⟨hpt, ?_⟩
  refine (tendsto_integral_min_sq_gaussian hAss.fisherInfoRate_posDef.inv.posSemidef).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun b hb ↦ (hpt b hb).liminf_eq.symm)

end HajekLowerBound

/-! ### 3. Local Asymptotic Minimax Bounds (`thm:local_asymptotic_minimax`) -/

section LocalAsymptoticMinimax

/-- Reparameterization identity equating the scaled local perturbation image
`(fun h ↦ θ₀ + (√T)⁻¹ • h) '' closedBall 0 c` with `closedBall θ₀ (c / √T)` for `T ≥ 1`. -/
theorem image_perturbation_closedBall_eq {I₀ : Type*} [Fintype I₀]
    (θ₀ : EuclideanSpace ℝ I₀) {c : ℝ} {T : ℕ} (hT : 0 < T) :
    (fun h ↦ θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h) '' Metric.closedBall (0 : EuclideanSpace ℝ I₀) c =
      Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)) := by
  have hr : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  ext θ
  simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hh hr.le
  · intro hθ
    refine ⟨Real.sqrt (T : ℝ) • (θ - θ₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hr.le, ← le_div_iff₀' hr]; exact hθ
    · rw [inv_smul_smul₀ hr.ne', add_sub_cancel]

/-- **Local Asymptotic Minimax Theorem (fixed truncation, `thm:local_asymptotic_minimax`)**:
for any bowl-shaped loss `W`, `b ≥ 0`, `ε > 0`, and arbitrary estimator sequence `T_hat`, there
exists `c > 0` such that the asymptotic local minimax risk over `‖θ - θ₀‖ ≤ c / √T` is at least
`∫ z, min b (W z) ∂N(0, I₀⁻¹) - ε`. -/
theorem ded_local_asymptotic_minimax_min {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    ∃ c > 0,
      ∫ z, min b (W z) ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) - ε ≤
        Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
          ∫ x, min b (W (Real.sqrt (T : ℝ) • (T_hat T x - θ)))
            ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ))))
          atTop := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  obtain ⟨c, hc, hle⟩ := localAsymptoticMinimax_min_bowlShaped (ded_hasLAN hDED hAss)
    hAss.fisherInfoRate_posDef (T := T_hat) (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    hW hb hε
  refine ⟨c, hc, hle.trans_eq ?_⟩
  refine Filter.liminf_congr ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
  rw [← image_perturbation_closedBall_eq θ₀ hT, Set.image_image]

/-- Limit-in-`c` form of `ded_local_asymptotic_minimax_min` (`eq:laminimax_general`). -/
theorem ded_local_asymptotic_minimax_min_tendsto {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    let g : ℝ → ℝ := fun c ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫ x, min b (W (Real.sqrt (T : ℝ) • (T_hat T x - θ)))
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop
    Tendsto g atTop (𝓝 (sSup (g '' Set.Ici (0 : ℝ)))) ∧
      ∫ z, min b (W z) ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ≤
        sSup (g '' Set.Ici (0 : ℝ)) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hmain := localAsymptoticMinimax_min_bowlShaped_tendsto (ded_hasLAN hDED hAss)
    hAss.fisherInfoRate_posDef (T := T_hat) (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    hW hb
  have heq : (fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫ x, min b (W (Real.sqrt (T : ℝ) • (T_hat T x - θ)))
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop) =
      fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun h ↦
        ∫ x, min b (W (Real.sqrt (T : ℝ) • (T_hat T x - (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))))
          ∂(safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))) ''
        Metric.closedBall 0 c)) atTop := by
    ext c
    refine Filter.liminf_congr ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
    rw [← image_perturbation_closedBall_eq θ₀ hT, Set.image_image]
  dsimp only; rw [heq]; exact hmain

/-- **Untruncated Local Asymptotic Minimax Theorem (`ℝ≥0∞`, `eq:laminimax_general`)**. -/
theorem ded_local_asymptotic_minimax {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    ∫⁻ z, ENNReal.ofReal (W z)
        ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ≤
      sSup ((fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
        ∫⁻ x, ENNReal.ofReal (W (Real.sqrt (T : ℝ) • (T_hat T x - θ)))
          ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ))))
        atTop) '' Set.Ici (0 : ℝ)) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hmain := localAsymptoticMinimax_bowlShaped (ded_hasLAN hDED hAss)
    hAss.fisherInfoRate_posDef (T := T_hat) (fun _ _ ↦ (measurable_of_finite _).aemeasurable) hW
  have heq : (fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫⁻ x, ENNReal.ofReal (W (Real.sqrt (T : ℝ) • (T_hat T x - θ)))
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop) =
      fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun h ↦
        ∫⁻ x, ENNReal.ofReal (W (Real.sqrt (T : ℝ) •
            (T_hat T x - (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))))
          ∂(safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))) ''
        Metric.closedBall 0 c)) atTop := by
    ext c
    refine Filter.liminf_congr ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
    rw [← image_perturbation_closedBall_eq θ₀ hT, Set.image_image]
  rw [heq]; exact hmain

/-- **Quadratic-Loss Local Asymptotic Minimax Trace Bound (`ℝ≥0∞`)**
(`thm:local_asymptotic_minimax`). -/
theorem ded_local_asymptotic_minimax_sq_trace {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    ENNReal.ofReal (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ≤
      sSup ((fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
        ∫⁻ x, ENNReal.ofReal ((T : ℝ) * ‖T_hat T x - θ‖ ^ 2)
          ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ))))
        atTop) '' Set.Ici (0 : ℝ)) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hmain := ded_local_asymptotic_minimax hDED hAss T_hat isBowlShaped_sq_norm
  have htr : ENNReal.ofReal (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) =
      ∫⁻ z : EuclideanSpace ℝ I₀, ENNReal.ofReal (‖z‖ ^ 2)
        ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
    rw [← integral_sq_norm_multivariateGaussian hAss.fisherInfoRate_posDef.inv.posSemidef]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
        (IsGaussian.memLp_id _ 2 (by simp))) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hfun : (fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫⁻ x, ENNReal.ofReal ((T : ℝ) * ‖T_hat T x - θ‖ ^ 2)
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop) =
      fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
        ∫⁻ x, ENNReal.ofReal (‖Real.sqrt (T : ℝ) • (T_hat T x - θ)‖ ^ 2)
          ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop := by
    simp_rw [scaled_sq_norm_eq]
  rw [htr, hfun]; exact hmain

/-- Truncated quadratic-loss local asymptotic minimax trace bound (`ℝ` `⨆ b` / `atTop` form,
`main.tex` L516–527). -/
theorem ded_local_asymptotic_minimax_sq_trace_liminf {I₀ Ω : Type*} [Fintype I₀]
    [DecidableEq I₀] [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    let g_trunc : ℝ → ℝ → ℝ := fun b c ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ‖ ^ 2)
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop
    Tendsto (fun b : ℝ ↦ sSup (g_trunc b '' Set.Ici (0 : ℝ))) atTop atTop ∨
      Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ ≤
        ⨆ b : ℝ, sSup (g_trunc b '' Set.Ici (0 : ℝ)) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hmain := localAsymptoticMinimax_sq_trace_liminf (ded_hasLAN hDED hAss)
    hAss.fisherInfoRate_posDef (T := T_hat) (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
  have heq (b c : ℝ) : Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ‖ ^ 2)
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop =
      Filter.liminf (fun T : ℕ ↦ sSup ((fun h ↦
        ∫ x, min b (‖Real.sqrt (T : ℝ) • (T_hat T x - (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))‖ ^ 2)
          ∂(safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))) ''
        Metric.closedBall 0 c)) atTop := by
    refine Filter.liminf_congr ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
    rw [← image_perturbation_closedBall_eq θ₀ hT, Set.image_image]
    simp_rw [scaled_sq_norm_eq]
  have heq_sSup : (fun b : ℝ ↦ sSup ((fun c ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫ x, min b ((T : ℝ) * ‖T_hat T x - θ‖ ^ 2)
        ∂(safeLaw Θ P G Y θ₀ T θ)) '' Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop) ''
      Set.Ici (0 : ℝ))) =
      fun b : ℝ ↦ sSup ((fun c ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun h ↦
        ∫ x, min b (‖Real.sqrt (T : ℝ) •
            (T_hat T x - (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))‖ ^ 2)
          ∂(safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))) ''
        Metric.closedBall 0 c)) atTop) '' Set.Ici (0 : ℝ)) := by
    ext b; exact congrArg (fun fn ↦ sSup (fn '' Set.Ici (0 : ℝ))) (funext (heq b))
  dsimp only at hmain ⊢
  rw [heq_sSup]
  exact hmain

/-- Guarded `ℝ`-valued untruncated quadratic-loss local asymptotic minimax bound
(`main.tex` L530–537). -/
theorem ded_local_asymptotic_minimax_sq_trace_real {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀) {R_max : ℝ}
    (hRisk_bdd : ∀ c ≥ 0, ∀ T : ℕ, ∀ θ ∈ Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)),
      ∫ x, (T : ℝ) * ‖T_hat T x - θ‖ ^ 2 ∂(safeLaw Θ P G Y θ₀ T θ) ≤ R_max) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ ≤
      sSup ((fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
        ∫ x, (T : ℝ) * ‖T_hat T x - θ‖ ^ 2 ∂(safeLaw Θ P G Y θ₀ T θ)) ''
        Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop) '' Set.Ici (0 : ℝ)) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hmain := localAsymptoticMinimax_sq_trace_real (ded_hasLAN hDED hAss)
    hAss.fisherInfoRate_posDef (T := T_hat) (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (R_max := R_max) (fun c hc T h hh ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT
      · simpa using hRisk_bdd 0 le_rfl 0 θ₀ (by simp)
      · simp_rw [scaled_sq_norm_eq]
        exact hRisk_bdd c hc T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)
          (by rw [← image_perturbation_closedBall_eq θ₀ hT]; exact ⟨h, hh, rfl⟩))
    (fun _ _ ↦ Integrable.of_finite)
  have heq : (fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun θ ↦
      ∫ x, (T : ℝ) * ‖T_hat T x - θ‖ ^ 2 ∂(safeLaw Θ P G Y θ₀ T θ)) ''
      Metric.closedBall θ₀ (c / Real.sqrt (T : ℝ)))) atTop) =
      fun c : ℝ ↦ Filter.liminf (fun T : ℕ ↦ sSup ((fun h ↦
        ∫ x, ‖Real.sqrt (T : ℝ) • (T_hat T x - (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))‖ ^ 2
          ∂(safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))) ''
        Metric.closedBall 0 c)) atTop := by
    ext c
    refine Filter.liminf_congr ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
    rw [← image_perturbation_closedBall_eq θ₀ hT, Set.image_image]
    simp_rw [scaled_sq_norm_eq]
  rw [heq]; exact hmain

end LocalAsymptoticMinimax

end Papers.arxiv_2605_23210

end
