module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08751.GaussianSampleCov
public import Papers.arxiv_2308_08751.LpConcentration

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Centered Sample Covariance, Effective-Dimension Rank, and Cross-Covariance $L^q$ Bounds

Proves deterministic rank and effective-dimension bounds for `sampleCov`, `kalmanCovUpdate`,
and `combinedAnalysisCov`, the $L^q$ operator-norm bound for the centered Bessel-corrected
Gaussian sample covariance, block-matrix operator-norm and effective-dimension helpers, and the
Gaussian sample cross-covariance $L^q$ bounds (`\label{lem:CrossCovarianceBound}`) for
*Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`), using standard Lean axioms
only.

## Main declarations

- `Papers.«arxiv-2308.08751».rank_sampleCov_le`,
  `Papers.«arxiv-2308.08751».effectiveDim_sampleCov_le`,
  `Papers.«arxiv-2308.08751».effectiveDim_kalmanCovUpdate_le`,
  `Papers.«arxiv-2308.08751».effectiveDim_kalmanCovUpdate_sampleCov_le`,
  `Papers.«arxiv-2308.08751».posSemidef_combinedAnalysisCov`,
  `Papers.«arxiv-2308.08751».effectiveDim_combinedAnalysisCov_le`: rank, PSD, and effective
  dimension invariance bounds for ensemble covariances.
- `Papers.«arxiv-2308.08751».centeredSampleCovLqConst`,
  `Papers.«arxiv-2308.08751».eLpNorm_sampleCov_sub_le`,
  `Papers.«arxiv-2308.08751».eLpNorm_sampleCov_sub_sqrt_le`: $L^q$ operator-norm concentration
  for the centered Bessel-corrected Gaussian sample covariance.
- `Papers.«arxiv-2308.08751».l2_opNorm_toBlocks₁₂_le`,
  `Papers.«arxiv-2308.08751».l2_opNorm_fromBlocks_diag_le_max`,
  `Papers.«arxiv-2308.08751».max_le_l2_opNorm_fromBlocks_diag`,
  `Papers.«arxiv-2308.08751».effectiveDim_fromBlocks_diag_le`: block-matrix `ℓ²` operator norm
  and effective-dimension bounds.
- `Papers.«arxiv-2308.08751».gaussianCrossCovLqConst`,
  `Papers.«arxiv-2308.08751».eLpNorm_sampleCrossCov_le`,
  `Papers.«arxiv-2308.08751».sampleCrossCov_linear_forecast_eq`,
  `Papers.«arxiv-2308.08751».eLpNorm_sampleCrossCov_scaled_le`: $L^q$ cross-covariance bounds
  (`\label{lem:CrossCovarianceBound}`) and scale-invariant form.

## Source correspondence

- `main.tex`: Section 5.1–5.3 effective-dimension invariance for
  sample and updated covariances, and Appendix B.2 Lemma `\label{lem:CrossCovarianceBound}`
  (lines 1502–1537).
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Deterministic Rank, PSD, and Effective-Dimension Bounds -/

section RankAndEffectiveDim

/-- The Bessel-corrected sample covariance of `N` particles has rank at most `N`. -/
theorem rank_sampleCov_le {N : ℕ} {d : Type*} [Fintype d] (x : Fin N → d → ℝ) :
    (sampleCov x).rank ≤ N := by
  classical
  let y : Fin N → d → ℝ := fun n ↦ x n - sampleMean x
  have hrange : LinearMap.range (sampleCov x).mulVecLin ≤ Submodule.span ℝ (Set.range y) := by
    rintro _ ⟨v, rfl⟩
    have hmul : (sampleCov x).mulVecLin v =
        ((N : ℝ) - 1)⁻¹ • ∑ n : Fin N, (y n ⬝ᵥ v) • y n := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sampleCov_apply,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, y, Pi.sub_apply]
      rw [Finset.mul_sum]
      calc ∑ j : d, (((N : ℝ) - 1)⁻¹ * ∑ n : Fin N, (x n i - sampleMean x i) *
              (x n j - sampleMean x j)) * v j
          = ∑ j : d, ∑ n : Fin N, ((N : ℝ) - 1)⁻¹ *
              ((x n j - sampleMean x j) * v j * (x n i - sampleMean x i)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ = ∑ n : Fin N, ((N : ℝ) - 1)⁻¹ *
              ((∑ j : d, (x n j - sampleMean x j) * v j) * (x n i - sampleMean x i)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmul]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
  have hcard : (Set.range y).toFinset.card ≤ N := by
    simpa [Set.toFinset_range] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin N)))
      (f := y)).trans_eq (Fintype.card_fin N)
  exact ((Submodule.finrank_mono hrange).trans (finrank_span_le_card (Set.range y))).trans hcard

/-- The effective dimension of `sampleCov x` is at most the ensemble size `N`. -/
theorem effectiveDim_sampleCov_le {N : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (x : Fin N → d → ℝ) :
    effectiveDim (sampleCov x) ≤ (N : ℝ) :=
  (effectiveDim_le_rank (sampleCov_posSemidef x)).trans (Nat.cast_le.mpr (rank_sampleCov_le x))

/-- The Kalman covariance update preserves rank bounds on effective dimension: for `C succeq 0`
and `Γ ≻ 0`, `effectiveDim (kalmanCovUpdate H Γ C) ≤ C.rank`. -/
theorem effectiveDim_kalmanCovUpdate_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {C : Matrix d d ℝ}
    (hC : C.PosSemidef) (hΓ : Γ.PosDef) :
    effectiveDim (kalmanCovUpdate H Γ C) ≤ (C.rank : ℝ) := by
  have hrank : (kalmanCovUpdate H Γ C).rank ≤ C.rank := by
    rw [kalmanCovUpdate_def]
    exact Matrix.rank_mul_le_right _ C
  exact (effectiveDim_le_rank (kalmanCovUpdate_posSemidef H hC hΓ)).trans
    (Nat.cast_le.mpr hrank)

/-- The Kalman covariance update applied to `sampleCov x` has effective dimension at most `N`. -/
theorem effectiveDim_kalmanCovUpdate_sampleCov_le {N : ℕ} {d k : Type*} [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    (hΓ : Γ.PosDef) (x : Fin N → d → ℝ) :
    effectiveDim (kalmanCovUpdate H Γ (sampleCov x)) ≤ (N : ℝ) :=
  (effectiveDim_kalmanCovUpdate_le H (sampleCov_posSemidef x) hΓ).trans
    (Nat.cast_le.mpr (rank_sampleCov_le x))

/-- For `φ ∈ {0, 1}` and `Γ ≻ 0`, the unified analysis covariance `combinedAnalysisCov` applied
to empirical forecast and perturbation moments is positive semidefinite. -/
theorem posSemidef_combinedAnalysisCov {N : ℕ} {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) (H : Matrix k d ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (uHat : Fin N → d → ℝ) (η : Fin N → k → ℝ) :
    (combinedAnalysisCov φ H Γ (sampleCov uHat) (sampleCov η)
      (sampleCrossCov uHat η)).PosSemidef := by
  rcases hφ with rfl | rfl
  · rw [combinedAnalysisCov_zero]
    exact kalmanCovUpdate_posSemidef H (sampleCov_posSemidef uHat) hΓ
  · rw [← (enkfAnalysis_eq_combinedAnalysis_one H hΓ uHat 0 η).2]
    exact sampleCov_posSemidef _

/-- For `φ ∈ {0, 1}` and `Γ ≻ 0`, the unified analysis covariance `combinedAnalysisCov` applied
to empirical forecast and perturbation moments has effective dimension at most `N`. -/
theorem effectiveDim_combinedAnalysisCov_le {N : ℕ} {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) (H : Matrix k d ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (uHat : Fin N → d → ℝ) (η : Fin N → k → ℝ) :
    effectiveDim (combinedAnalysisCov φ H Γ (sampleCov uHat) (sampleCov η)
      (sampleCrossCov uHat η)) ≤ (N : ℝ) := by
  rcases hφ with rfl | rfl
  · rw [combinedAnalysisCov_zero]
    exact effectiveDim_kalmanCovUpdate_sampleCov_le H hΓ uHat
  · rw [← (enkfAnalysis_eq_combinedAnalysis_one H hΓ uHat 0 η).2]
    exact effectiveDim_sampleCov_le _

end RankAndEffectiveDim

/-! ### 2. Centered Bessel-Corrected Sample Covariance `L^q` Bound -/

section CenteredSampleCovLq

/-- Explicit universal constant for the centered Bessel-corrected Gaussian sample covariance `L^q`
operator-norm bound. -/
noncomputable def centeredSampleCovLqConst (q : ℝ) : ℝ :=
  2 * gaussianSampleCovLqConst q + 2 * (gaussianMeanLqConst (2 * q)) ^ 2 + 2

/-- Definitional unfolding of `centeredSampleCovLqConst`. -/
lemma centeredSampleCovLqConst_def (q : ℝ) :
    centeredSampleCovLqConst q =
      2 * gaussianSampleCovLqConst q + 2 * (gaussianMeanLqConst (2 * q)) ^ 2 + 2 := by rfl

/-- Strict positivity of `centeredSampleCovLqConst q` for `0 ≤ q`. -/
lemma centeredSampleCovLqConst_pos {q : ℝ} (hq : 0 ≤ q) :
    0 < centeredSampleCovLqConst q := by
  rw [centeredSampleCovLqConst_def, gaussianSampleCovLqConst_def]
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  positivity

private lemma centeredSampleCovLqConst_ge_two {q : ℝ} (hq : 0 ≤ q) :
    2 ≤ centeredSampleCovLqConst q := by
  rw [centeredSampleCovLqConst_def, gaussianSampleCovLqConst_def]
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have h1 : 0 ≤ 2 * (21000 * (400000000 ^ 2 + 400000000 + 1) + 64 * 400000001 * Real.sqrt q +
      256 * q) := by positivity
  have h2 : 0 ≤ 2 * (gaussianMeanLqConst (2 * q)) ^ 2 := by positivity
  linarith

private lemma hasLaw_sub_mean_multivariateGaussian {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (X ω - μ)) (multivariateGaussian 0 S) P := by
  let f : EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun z ↦ -WithLp.toLp 2 μ + (1 : ℝ) • z
  have hf_meas : Measurable f := by fun_prop
  have hcomp : (fun ω ↦ WithLp.toLp 2 (X ω - μ)) = f ∘ (fun ω ↦ WithLp.toLp 2 (X ω)) := by
    ext ω i; simp [f, sub_eq_add_neg, add_comm]
  refine ⟨hcomp ▸ hf_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX.aemeasurable,
    hX.map_eq, TauCeti.Probability.map_add_smul_multivariateGaussian (WithLp.toLp 2 μ) hS]
  simp

private lemma sampleCov_const_eq_zero {N : ℕ} (hN : 0 < N) {d : Type*} (μ : d → ℝ) :
    sampleCov (fun _ : Fin N ↦ μ) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i j
  simp [sampleCov_apply, sampleMean_apply, inv_mul_cancel_left₀ hNne]

/-- **$L^q$ operator-norm concentration for centered Bessel-corrected Gaussian sample covariance**:
for i.i.d. $X_1, \dots, X_N \sim \mathcal{N}(\mu, S)$ ($N \ge 1$, $S \succeq 0$) and $q \ge 1$,
$\|\,\|\widehat{S} - S\|_{\mathrm{op}}\,\|_q \le C_c(q) \|S\|_{\mathrm{op}}
\max(\sqrt{r_2(S)/N}, r_2(S)/N)$. -/
theorem eLpNorm_sampleCov_sub_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ‖sampleCov (fun n ↦ X n ω) - S‖) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal
        (centeredSampleCovLqConst q * ‖S‖ *
          max (Real.sqrt (effectiveDim S / N)) (effectiveDim S / N)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hq0 : 0 < q := by linarith
  by_cases hS0 : S = 0
  · subst hS0
    have hXn_ae : ∀ n : Fin N, ∀ᵐ ω ∂P, WithLp.toLp 2 (X n ω) = WithLp.toLp 2 μ := fun n ↦ by
      have hmap := (hX n).map_eq
      rw [TauCeti.Probability.multivariateGaussian_zero_right] at hmap
      have hnull : P ((fun ω ↦ WithLp.toLp 2 (X n ω)) ⁻¹'
          ({WithLp.toLp 2 μ}ᶜ)) = 0 := by
        rw [← Measure.map_apply_of_aemeasurable (hX n).aemeasurable
          (measurableSet_singleton _).compl, hmap]
        simp
      exact ae_iff.mpr hnull
    have hae : ∀ᵐ ω ∂P, ‖sampleCov (fun n ↦ X n ω) - (0 : Matrix d d ℝ)‖ = 0 := by
      filter_upwards [ae_all_iff.mpr hXn_ae] with ω hω
      have hconst : (fun n ↦ X n ω) = fun _ ↦ μ := by
        funext n; ext i
        exact congrArg (fun v : EuclideanSpace ℝ d ↦ v i) (hω n)
      rw [hconst, sampleCov_const_eq_zero hN μ, sub_zero, norm_zero]
    rw [eLpNorm_congr_ae hae]
    simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1le : 1 ≤ effectiveDim S := one_le_effectiveDim hS hS0
  have hSnorm_nn : 0 ≤ ‖S‖ := norm_nonneg S
  set r : ℝ := effectiveDim S / (N : ℝ)
  set M : ℝ := max (Real.sqrt r) r
  have hr_nn : 0 ≤ r := div_nonneg (effectiveDim_nonneg hS) hNpos.le
  have hM_nn : 0 ≤ M := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | hN2
  · have hzero : ∀ ω, sampleCov (fun n ↦ X n ω) = 0 := fun ω ↦ by
      ext i j; simp [sampleCov_apply]
    have hconst : (fun ω ↦ ‖sampleCov (fun n ↦ X n ω) - S‖) = fun _ ↦ ‖S‖ := by
      funext ω; simp [hzero ω]
    rw [hconst, eLpNorm_const_of_isProbabilityMeasure ‖S‖ hq0, abs_of_nonneg hSnorm_nn]
    apply ENNReal.ofReal_le_ofReal
    have hr1 : 1 ≤ M := by
      have : 1 ≤ r := by simpa [r] using h1le
      exact this.trans (le_max_right _ _)
    have hc2 : 1 ≤ centeredSampleCovLqConst q := by
      linarith [centeredSampleCovLqConst_ge_two hq0.le]
    calc ‖S‖ = 1 * ‖S‖ * 1 := by ring
      _ ≤ centeredSampleCovLqConst q * ‖S‖ * M := by gcongr
  · let Y : Fin N → Ω → d → ℝ := fun n ω ↦ X n ω - μ
    have hY_indep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (Y n ω)) P := by
      have hcomp : (fun n ω ↦ WithLp.toLp 2 (Y n ω)) =
          fun n ω ↦ WithLp.toLp 2 (X n ω) - WithLp.toLp 2 μ := by
        ext n ω i; simp [Y]
      rw [hcomp]
      exact hindep.comp (fun _ z ↦ z - WithLp.toLp 2 μ) (fun _ ↦ by fun_prop)
    have hY_law : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (Y n ω)) (multivariateGaussian 0 S) P :=
      fun n ↦ hasLaw_sub_mean_multivariateGaussian (hX n) hS
    have hX_aem : ∀ n : Fin N, AEMeasurable (fun ω ↦ X n ω) P := fun n ↦
      (WithLp.measurable_ofLp 2 (d → ℝ)).comp_aemeasurable (hX n).aemeasurable
    have hf_aes : AEStronglyMeasurable (fun ω ↦ ‖sampleCov (fun n ↦ X n ω) - S‖) P := by
      have hcont : Continuous (fun y : Fin N → d → ℝ ↦ ‖sampleCov y - S‖) := by
        refine Continuous.norm (continuous_matrix fun i j ↦ ?_)
        simp only [Matrix.sub_apply, sampleCov_apply, sampleMean_apply]; fun_prop
      exact (hcont.measurable.comp_aemeasurable (AEMeasurable.of_eval hX_aem)).aestronglyMeasurable
    have hmean_aes : AEStronglyMeasurable
        (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)) P := by
      have hcont : Continuous (fun y : Fin N → d → ℝ ↦ vecL2Norm (sampleMean y - μ)) := by
        simp only [vecL2Norm_def]
        refine (continuous_norm.comp (PiLp.continuous_toLp 2 _)).comp ?_
        refine continuous_pi fun i ↦ ?_
        simp only [Pi.sub_apply, sampleMean_apply]; fun_prop
      exact (hcont.measurable.comp_aemeasurable (AEMeasurable.of_eval hX_aem)).aestronglyMeasurable
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hc1_le : (N : ℝ) / ((N : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hN1_pos]; linarith
    have hc2_le : 1 / ((N : ℝ) - 1) ≤ 2 * M := by
      have h1 : 1 / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) := by
        rw [div_le_div_iff₀ hN1_pos hNpos]; linarith
      have h2 : 2 / (N : ℝ) ≤ 2 * r := by
        calc 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
          _ ≤ 2 * (effectiveDim S / (N : ℝ)) := by gcongr
          _ = 2 * r := rfl
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two))
    have hpt : ∀ ω, ‖‖sampleCov (fun n ↦ X n ω) - S‖‖ ≤
        2 * ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖ +
          2 * vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2 +
          2 * ‖S‖ * M := by
      intro ω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hident : sampleCov (fun n ↦ X n ω) - S =
          ((N : ℝ) / ((N : ℝ) - 1)) • (uncenteredSampleCov (fun n ↦ Y n ω) - S) -
            ((N : ℝ) / ((N : ℝ) - 1)) •
              Matrix.vecMulVec (sampleMean (fun n ↦ X n ω) - μ)
                (sampleMean (fun n ↦ X n ω) - μ) +
            (1 / ((N : ℝ) - 1)) • S := by
        rw [sampleCov_eq_uncentered_sub hN2 (fun n ↦ X n ω) μ]
        ext i j
        simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hN1_pos.ne']
        ring
      have htri : ‖sampleCov (fun n ↦ X n ω) - S‖ ≤
          ((N : ℝ) / ((N : ℝ) - 1)) * ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖ +
            ((N : ℝ) / ((N : ℝ) - 1)) *
              vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2 +
            (1 / ((N : ℝ) - 1)) * ‖S‖ := by
        rw [hident]
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
          exact mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_le _ _) (by positivity)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine htri.trans ?_
      have hn1 : 0 ≤ ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖ := norm_nonneg _
      have hn2 : 0 ≤ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2 := sq_nonneg _
      have h1 : ((N : ℝ) / ((N : ℝ) - 1)) * ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖ ≤
          2 * ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖ :=
        mul_le_mul_of_nonneg_right hc1_le hn1
      have h2 : ((N : ℝ) / ((N : ℝ) - 1)) * vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2 ≤
          2 * vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2 :=
        mul_le_mul_of_nonneg_right hc1_le hn2
      have h3 : (1 / ((N : ℝ) - 1)) * ‖S‖ ≤ 2 * ‖S‖ * M :=
        (mul_le_mul_of_nonneg_right hc2_le hSnorm_nn).trans_eq (by ring)
      linarith
    have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
    have hgs : 0 ≤ gaussianSampleCovLqConst q := (gaussianSampleCovLqConst_pos hq).le
    have hgm : 0 ≤ gaussianMeanLqConst (2 * q) := (gaussianMeanLqConst_pos (2 * q)).le
    have hterm1 : eLpNorm (fun ω ↦ 2 * ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖)
        (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (2 * gaussianSampleCovLqConst q * ‖S‖ * M) := by
      change eLpNorm ((2 : ℝ) • fun ω ↦ ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖)
        (ENNReal.ofReal q) P ≤ _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg zero_le_two]
      have hkl := eLpNorm_uncenteredSampleCov_sub_le hN hY_indep hY_law hS hq
      calc ENNReal.ofReal 2 *
              eLpNorm (fun ω ↦ ‖uncenteredSampleCov (fun n ↦ Y n ω) - S‖) (ENNReal.ofReal q) P
          ≤ ENNReal.ofReal 2 * ENNReal.ofReal (gaussianSampleCovLqConst q * ‖S‖ * M) := by gcongr
        _ = ENNReal.ofReal (2 * gaussianSampleCovLqConst q * ‖S‖ * M) := by
            rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
    have hterm2 : eLpNorm (fun ω ↦ 2 * vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2)
        (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (2 * (gaussianMeanLqConst (2 * q)) ^ 2 * ‖S‖ * M) := by
      change eLpNorm ((2 : ℝ) • fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ 2)
        (ENNReal.ofReal q) P ≤ _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg zero_le_two,
        eLpNorm_sq_eq hmean_aes hq0]
      have hmn := eLpNorm_sampleMean_sub_le hN hindep hX hS (by linarith : 1 ≤ 2 * q)
      have hsq_le : (eLpNorm (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ))
          (ENNReal.ofReal (2 * q)) P) ^ 2 ≤
          ENNReal.ofReal ((gaussianMeanLqConst (2 * q)) ^ 2 * (S.trace / (N : ℝ))) := by
        calc (eLpNorm (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ))
                (ENNReal.ofReal (2 * q)) P) ^ 2
            ≤ (ENNReal.ofReal (gaussianMeanLqConst (2 * q) *
                Real.sqrt (S.trace / (N : ℝ)))) ^ 2 := pow_le_pow_left' hmn 2
          _ = ENNReal.ofReal ((gaussianMeanLqConst (2 * q) *
                Real.sqrt (S.trace / (N : ℝ))) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
          _ = ENNReal.ofReal ((gaussianMeanLqConst (2 * q)) ^ 2 * (S.trace / (N : ℝ))) := by
              congr 1; rw [mul_pow, Real.sq_sqrt (div_nonneg hS.trace_nonneg hNpos.le)]
      have htr_le : S.trace / (N : ℝ) ≤ ‖S‖ * M := by
        rw [trace_eq_l2_opNorm_mul_effectiveDim hS, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hSnorm_nn
      calc ENNReal.ofReal 2 * (eLpNorm (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ))
              (ENNReal.ofReal (2 * q)) P) ^ 2
          ≤ ENNReal.ofReal 2 *
              ENNReal.ofReal ((gaussianMeanLqConst (2 * q)) ^ 2 * (S.trace / (N : ℝ))) := by
            gcongr
        _ ≤ ENNReal.ofReal 2 *
              ENNReal.ofReal ((gaussianMeanLqConst (2 * q)) ^ 2 * (‖S‖ * M)) := by gcongr
        _ = ENNReal.ofReal (2 * (gaussianMeanLqConst (2 * q)) ^ 2 * ‖S‖ * M) := by
            rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
    have hterm3 : eLpNorm (fun _ : Ω ↦ 2 * ‖S‖ * M) (ENNReal.ofReal q) P =
        ENNReal.ofReal (2 * ‖S‖ * M) := by
      rw [eLpNorm_const_of_isProbabilityMeasure _ hq0, abs_of_nonneg (by positivity)]
    refine (eLpNorm_mono_real_ae hf_aes (ae_of_all _ hpt)).trans ?_
    refine (eLpNorm_add_le hp).trans ?_
    refine (add_le_add (eLpNorm_add_le hp) le_rfl).trans ?_
    refine (add_le_add (add_le_add hterm1 hterm2) hterm3.le).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [centeredSampleCovLqConst_def]
    ring

/-- Effective-dimension regime corollary (`r₂(S) ≤ N`): simplifies `max (√(r₂(S)/N)) (r₂(S)/N)`
to `√(r₂(S)/N)`. -/
theorem eLpNorm_sampleCov_sub_sqrt_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) (hNeff : effectiveDim S ≤ (N : ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ‖sampleCov (fun n ↦ X n ω) - S‖) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal
        (centeredSampleCovLqConst q * ‖S‖ * Real.sqrt (effectiveDim S / N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_nn : 0 ≤ effectiveDim S / (N : ℝ) := div_nonneg (effectiveDim_nonneg hS) hNpos.le
  have hr_le : effectiveDim S / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hNeff hNpos.le
  have hsq : effectiveDim S / (N : ℝ) ≤ Real.sqrt (effectiveDim S / (N : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  refine (eLpNorm_sampleCov_sub_le hN hindep hX hS hq).trans_eq ?_
  rw [max_eq_left hsq]

end CenteredSampleCovLq

/-! ### 3. Block-Matrix Bounds and Cross-Covariance `L^q` Concentration -/

section CrossCovarianceBounds

/-- The top-right block `B.toBlocks₁₂` of a block matrix has `ℓ²` operator norm bounded by `‖B‖`.
-/
theorem l2_opNorm_toBlocks₁₂_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (B : Matrix (d ⊕ k) (d ⊕ k) ℝ) :
    ‖B.toBlocks₁₂‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  let vExt : EuclideanSpace ℝ (d ⊕ k) := WithLp.toLp 2 (Sum.elim 0 v.ofLp)
  have hv_norm : ‖vExt‖ = ‖v‖ := by
    have hsq : ‖vExt‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [vExt]
    nlinarith [norm_nonneg vExt, norm_nonneg v]
  have hcoord (i : d) :
      (B.toBlocks₁₂.toEuclideanLin v) i = (B.toEuclideanLin vExt) (Sum.inl i) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.toBlocks₁₂, Matrix.of_apply, Fintype.sum_sum_type, vExt, PiLp.toLp_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  have hnorm_le : ‖B.toBlocks₁₂.toEuclideanLin v‖ ≤ ‖B.toEuclideanLin vExt‖ := by
    have hsq : ‖B.toBlocks₁₂.toEuclideanLin v‖ ^ 2 ≤ ‖B.toEuclideanLin vExt‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp_rw [hcoord]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (B.toBlocks₁₂.toEuclideanLin v), norm_nonneg (B.toEuclideanLin vExt)]
  have hop : ‖B.toEuclideanLin vExt‖ ≤ ‖B‖ * ‖vExt‖ := by
    simpa [Matrix.l2_opNorm_def] using B.toEuclideanLin.toContinuousLinearMap.le_opNorm vExt
  exact hnorm_le.trans (hop.trans_eq (congrArg (‖B‖ * ·) hv_norm))

/-- Upper bound `‖Matrix.fromBlocks C 0 0 Γ‖ ≤ max ‖C‖ ‖Γ‖` for the `ℓ²` operator norm of a
block-diagonal matrix. -/
theorem l2_opNorm_fromBlocks_diag_le_max {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (C : Matrix d d ℝ) (Γ : Matrix k k ℝ) :
    ‖Matrix.fromBlocks C 0 0 Γ‖ ≤ max ‖C‖ ‖Γ‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg C)) fun x ↦ ?_
  let x₁ : EuclideanSpace ℝ d := WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
  let x₂ : EuclideanSpace ℝ k := WithLp.toLp 2 (fun j ↦ x (Sum.inr j))
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  have h1 (i : d) : ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin x) (Sum.inl i) =
      (C.toEuclideanLin x₁) i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, x₁]
  have h2 (j : k) : ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin x) (Sum.inr j) =
      (Γ.toEuclideanLin x₂) j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, x₂]
  have hC_op : ‖C.toEuclideanLin x₁‖ ≤ ‖C‖ * ‖x₁‖ := by
    simpa [Matrix.l2_opNorm_def] using C.toEuclideanLin.toContinuousLinearMap.le_opNorm x₁
  have hΓ_op : ‖Γ.toEuclideanLin x₂‖ ≤ ‖Γ‖ * ‖x₂‖ := by
    simpa [Matrix.l2_opNorm_def] using Γ.toEuclideanLin.toContinuousLinearMap.le_opNorm x₂
  have hsq : ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin x‖ ^ 2 ≤
      (max ‖C‖ ‖Γ‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp_rw [h1, h2]
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
    have hs1 : ‖C.toEuclideanLin x₁‖ ^ 2 ≤ (max ‖C‖ ‖Γ‖ * ‖x₁‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hC_op.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2)
    have hs2 : ‖Γ.toEuclideanLin x₂‖ ^ 2 ≤ (max ‖C‖ ‖Γ‖ * ‖x₂‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hΓ_op.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2)
    calc ‖C.toEuclideanLin x₁‖ ^ 2 + ‖Γ.toEuclideanLin x₂‖ ^ 2
        ≤ (max ‖C‖ ‖Γ‖ * ‖x₁‖) ^ 2 + (max ‖C‖ ‖Γ‖ * ‖x₂‖) ^ 2 := add_le_add hs1 hs2
      _ = max ‖C‖ ‖Γ‖ ^ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by ring
      _ = (max ‖C‖ ‖Γ‖ * ‖x‖) ^ 2 := by rw [← hx_sq]; ring
  change ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin x‖ ≤ max ‖C‖ ‖Γ‖ * ‖x‖
  nlinarith [norm_nonneg ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin x),
    mul_nonneg (le_trans (norm_nonneg C) (le_max_left ‖C‖ ‖Γ‖)) (norm_nonneg x)]

/-- Lower bound `max ‖C‖ ‖Γ‖ ≤ ‖Matrix.fromBlocks C 0 0 Γ‖` for the `ℓ²` operator norm of a
block-diagonal matrix. -/
theorem max_le_l2_opNorm_fromBlocks_diag {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (C : Matrix d d ℝ) (Γ : Matrix k k ℝ) :
    max ‖C‖ ‖Γ‖ ≤ ‖Matrix.fromBlocks C 0 0 Γ‖ := by
  have hC : ‖C‖ ≤ ‖Matrix.fromBlocks C 0 0 Γ‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let vExt : EuclideanSpace ℝ (d ⊕ k) := WithLp.toLp 2 (Sum.elim v.ofLp 0)
    have hv : ‖vExt‖ = ‖v‖ := by
      have hsq : ‖vExt‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp [vExt]
      nlinarith [norm_nonneg vExt, norm_nonneg v]
    have hcoord (i : d) : (C.toEuclideanLin v) i =
        ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin vExt) (Sum.inl i) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, vExt]
    have hnorm : ‖C.toEuclideanLin v‖ ≤ ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin vExt‖ := by
      have hsq : ‖C.toEuclideanLin v‖ ^ 2 ≤
          ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin vExt‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp_rw [hcoord]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [norm_nonneg (C.toEuclideanLin v),
        norm_nonneg ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin vExt)]
    have hop : ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin vExt‖ ≤
        ‖Matrix.fromBlocks C 0 0 Γ‖ * ‖vExt‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.fromBlocks C 0 0 Γ).toEuclideanLin.toContinuousLinearMap.le_opNorm vExt
    exact hnorm.trans (hop.trans_eq (congrArg (‖Matrix.fromBlocks C 0 0 Γ‖ * ·) hv))
  have hΓ : ‖Γ‖ ≤ ‖Matrix.fromBlocks C 0 0 Γ‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    let wExt : EuclideanSpace ℝ (d ⊕ k) := WithLp.toLp 2 (Sum.elim 0 w.ofLp)
    have hw : ‖wExt‖ = ‖w‖ := by
      have hsq : ‖wExt‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp [wExt]
      nlinarith [norm_nonneg wExt, norm_nonneg w]
    have hcoord (j : k) : (Γ.toEuclideanLin w) j =
        ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin wExt) (Sum.inr j) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, wExt]
    have hnorm : ‖Γ.toEuclideanLin w‖ ≤ ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin wExt‖ := by
      have hsq : ‖Γ.toEuclideanLin w‖ ^ 2 ≤
          ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin wExt‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp_rw [hcoord]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [norm_nonneg (Γ.toEuclideanLin w),
        norm_nonneg ((Matrix.fromBlocks C 0 0 Γ).toEuclideanLin wExt)]
    have hop : ‖(Matrix.fromBlocks C 0 0 Γ).toEuclideanLin wExt‖ ≤
        ‖Matrix.fromBlocks C 0 0 Γ‖ * ‖wExt‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.fromBlocks C 0 0 Γ).toEuclideanLin.toContinuousLinearMap.le_opNorm wExt
    exact hnorm.trans (hop.trans_eq (congrArg (‖Matrix.fromBlocks C 0 0 Γ‖ * ·) hw))
  exact max_le hC hΓ

/-- Effective dimension of a block-diagonal PSD matrix is at most the sum of the block effective
dimensions. -/
theorem effectiveDim_fromBlocks_diag_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {C : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    (hC : C.PosSemidef) (hΓ : Γ.PosSemidef) :
    effectiveDim (Matrix.fromBlocks C 0 0 Γ) ≤ effectiveDim C + effectiveDim Γ := by
  let B : Matrix (d ⊕ k) (d ⊕ k) ℝ := Matrix.fromBlocks C 0 0 Γ
  by_cases hB0 : B = 0
  · rw [show Matrix.fromBlocks C 0 0 Γ = B from rfl, hB0, effectiveDim_zero]
    exact add_nonneg (effectiveDim_nonneg hC) (effectiveDim_nonneg hΓ)
  · have hBnorm : 0 < ‖B‖ := norm_pos_iff.mpr hB0
    have htr : B.trace = C.trace + Γ.trace := by
      simp [B, Matrix.trace, Fintype.sum_sum_type]
    have hC_le : ‖C‖ ≤ ‖B‖ := (le_max_left _ _).trans (max_le_l2_opNorm_fromBlocks_diag C Γ)
    have hΓ_le : ‖Γ‖ ≤ ‖B‖ := (le_max_right _ _).trans (max_le_l2_opNorm_fromBlocks_diag C Γ)
    rw [show Matrix.fromBlocks C 0 0 Γ = B from rfl, effectiveDim_def, div_le_iff₀ hBnorm, htr,
      trace_eq_l2_opNorm_mul_effectiveDim hC, trace_eq_l2_opNorm_mul_effectiveDim hΓ]
    calc ‖C‖ * effectiveDim C + ‖Γ‖ * effectiveDim Γ
        ≤ ‖B‖ * effectiveDim C + ‖B‖ * effectiveDim Γ :=
          add_le_add (mul_le_mul_of_nonneg_right hC_le (effectiveDim_nonneg hC))
            (mul_le_mul_of_nonneg_right hΓ_le (effectiveDim_nonneg hΓ))
      _ = (effectiveDim C + effectiveDim Γ) * ‖B‖ := by ring

private lemma map_pair_pi_eq_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} (μ : Fin N → Measure α) (ν : Fin N → Measure β)
      [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)],
      ((Measure.pi μ).prod (Measure.pi ν)).map (fun p n ↦ (p.1 n, p.2 n)) =
        Measure.pi (fun n ↦ (μ n).prod (ν n))
  | 0, μ, ν, _, _ => by
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      subst huniv
      have hm : Measurable (fun (p : (Fin 0 → α) × (Fin 0 → β)) (n : Fin 0) ↦ (p.1 n, p.2 n)) :=
        measurable_pi_iff.mpr fun n ↦ Fin.elim0 n
      rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  | N + 1, μ, ν, _, _ => by
    let e₁ : (Fin (N + 1) → α) ≃ᵐ α × (Fin N → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α) 0
    let e₂ : (Fin (N + 1) → β) ≃ᵐ β × (Fin N → β) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ β) 0
    let e₃ : (Fin (N + 1) → α × β) ≃ᵐ (α × β) × (Fin N → α × β) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α × β) 0
    have he₁ : MeasurePreserving e₁ (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun i ↦ μ (Fin.succ i))) := by
      simpa [e₁, Fin.succAbove_zero] using measurePreserving_piFinSuccAbove μ 0
    have he₂ : MeasurePreserving e₂ (Measure.pi ν)
        ((ν 0).prod (Measure.pi fun i ↦ ν (Fin.succ i))) := by
      simpa [e₂, Fin.succAbove_zero] using measurePreserving_piFinSuccAbove ν 0
    have he₃ : MeasurePreserving e₃ (Measure.pi fun n ↦ (μ n).prod (ν n))
        (((μ 0).prod (ν 0)).prod
          (Measure.pi fun i ↦ (μ (Fin.succ i)).prod (ν (Fin.succ i)))) := by
      simpa [e₃, Fin.succAbove_zero] using
        measurePreserving_piFinSuccAbove (fun n ↦ (μ n).prod (ν n)) 0
    let μ' : Measure (Fin N → α) := Measure.pi fun i ↦ μ (Fin.succ i)
    let ν' : Measure (Fin N → β) := Measure.pi fun i ↦ ν (Fin.succ i)
    have h_ih : MeasurePreserving (fun (p : (Fin N → α) × (Fin N → β)) i ↦ (p.1 i, p.2 i))
        (μ'.prod ν') (Measure.pi fun i ↦ (μ (Fin.succ i)).prod (ν (Fin.succ i))) :=
      ⟨measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd),
        map_pair_pi_eq_pi_prod (fun i ↦ μ (Fin.succ i)) (fun i ↦ ν (Fin.succ i))⟩
    have hS₁ : MeasurePreserving MeasurableEquiv.prodAssoc
        (((μ 0).prod μ').prod ((ν 0).prod ν'))
        ((μ 0).prod (μ'.prod ((ν 0).prod ν'))) := measurePreserving_prodAssoc _ _ _
    have hS₂ : MeasurePreserving (Prod.map id MeasurableEquiv.prodAssoc.symm)
        ((μ 0).prod (μ'.prod ((ν 0).prod ν')))
        ((μ 0).prod ((μ'.prod (ν 0)).prod ν')) :=
      (MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _).symm
    have hS₃ : MeasurePreserving (Prod.map id (Prod.map Prod.swap id))
        ((μ 0).prod ((μ'.prod (ν 0)).prod ν'))
        ((μ 0).prod (((ν 0).prod μ').prod ν')) :=
      (MeasurePreserving.id _).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))
    have hS₄ : MeasurePreserving (Prod.map id MeasurableEquiv.prodAssoc)
        ((μ 0).prod (((ν 0).prod μ').prod ν'))
        ((μ 0).prod ((ν 0).prod (μ'.prod ν'))) :=
      (MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)
    have hS₅ : MeasurePreserving MeasurableEquiv.prodAssoc.symm
        ((μ 0).prod ((ν 0).prod (μ'.prod ν')))
        (((μ 0).prod (ν 0)).prod (μ'.prod ν')) :=
      (measurePreserving_prodAssoc _ _ _).symm
    have h_all := he₃.symm.comp
      (((MeasurePreserving.id ((μ 0).prod (ν 0))).prod h_ih).comp
        (hS₅.comp (hS₄.comp (hS₃.comp (hS₂.comp (hS₁.comp (he₁.prod he₂)))))))
    rw [← h_all.map_eq]
    congr 1
    funext p n
    dsimp only [e₁, e₂, e₃, Function.comp_apply, id_eq, Prod.map_apply,
      MeasurableEquiv.prodAssoc, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) n
    · simp [Fin.consEquiv_apply, Fin.consEquiv_symm_apply]
    · exact Prod.ext rfl rfl

private lemma indep_block_sub_mean_multivariateGaussian {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {u : Fin N → Ω → d → ℝ} {η : Fin N → Ω → k → ℝ}
    {m : d → ℝ} {C : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    (hindU : iIndepFun (fun n ω ↦ WithLp.toLp 2 (u n ω)) P)
    (hindη : iIndepFun (fun n ω ↦ WithLp.toLp 2 (η n ω)) P)
    (hindPair : IndepFun (fun ω n ↦ WithLp.toLp 2 (u n ω))
      (fun ω n ↦ WithLp.toLp 2 (η n ω)) P)
    (hu : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (u n ω))
      (multivariateGaussian (WithLp.toLp 2 m) C) P)
    (hη : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (η n ω)) (multivariateGaussian 0 Γ) P)
    (hC : C.PosSemidef) (hΓ : Γ.PosSemidef) :
    let Z : Fin N → Ω → (d ⊕ k) → ℝ := fun n ω ↦ Sum.elim (u n ω - m) (η n ω)
    iIndepFun (fun n ω ↦ WithLp.toLp 2 (Z n ω)) P ∧
      ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (Z n ω))
        (multivariateGaussian 0 (Matrix.fromBlocks C 0 0 Γ)) P := by
  intro Z
  let B : Matrix (d ⊕ k) (d ⊕ k) ℝ := Matrix.fromBlocks C 0 0 Γ
  have hB_psd : B.PosSemidef := Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hC, hΓ⟩
  let U₀ : Fin N → Ω → EuclideanSpace ℝ d := fun n ω ↦ WithLp.toLp 2 (u n ω - m)
  let E₀ : Fin N → Ω → EuclideanSpace ℝ k := fun n ω ↦ WithLp.toLp 2 (η n ω)
  have hU₀_indep : iIndepFun U₀ P := by
    have hcomp : U₀ = fun n ω ↦ WithLp.toLp 2 (u n ω) - WithLp.toLp 2 m := by
      ext n ω i; simp [U₀]
    rw [hcomp]
    exact hindU.comp (fun _ z ↦ z - WithLp.toLp 2 m) (fun _ ↦ by fun_prop)
  have hU₀_law : ∀ n, HasLaw (U₀ n) (multivariateGaussian 0 C) P :=
    fun n ↦ hasLaw_sub_mean_multivariateGaussian (hu n) hC
  have hE₀_indep : iIndepFun E₀ P := hindη
  have hE₀_law : ∀ n, HasLaw (E₀ n) (multivariateGaussian 0 Γ) P := hη
  let μ₀ : Measure (EuclideanSpace ℝ d) := multivariateGaussian 0 C
  let ν₀ : Measure (EuclideanSpace ℝ k) := multivariateGaussian 0 Γ
  have hG_prod : (multivariateGaussian (0 : EuclideanSpace ℝ (d ⊕ k)) B).map
      EuclideanSpace.sumEquivProd = μ₀.prod ν₀ := by
    have hsub0 : B.submatrix Sum.inl Sum.inr = 0 := by ext i j; simp [B]
    have hindG := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ (d ⊕ k)) hB_psd).mpr hsub0
    have hm_fst : (multivariateGaussian (0 : EuclideanSpace ℝ (d ⊕ k)) B).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) = μ₀ := by
      have heq : (fun x : EuclideanSpace ℝ (d ⊕ k) ↦ (EuclideanSpace.sumEquivProd x).1) =
          fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i)) := rfl
      have hsub1 : B.submatrix Sum.inl Sum.inl = C := by ext i j; simp [B]
      have h0 : (WithLp.toLp 2 fun _ : d ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ d) := by ext; simp
      rw [heq]
      simpa [hsub1, h0] using TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (d ⊕ k)) hB_psd Sum.inl
    have hm_snd : (multivariateGaussian (0 : EuclideanSpace ℝ (d ⊕ k)) B).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) = ν₀ := by
      have heq : (fun x : EuclideanSpace ℝ (d ⊕ k) ↦ (EuclideanSpace.sumEquivProd x).2) =
          fun x ↦ WithLp.toLp 2 (fun j ↦ x (Sum.inr j)) := rfl
      have hsub2 : B.submatrix Sum.inr Sum.inr = Γ := by ext i j; simp [B]
      have h0 : (WithLp.toLp 2 fun _ : k ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ k) := by ext; simp
      rw [heq]
      simpa [hsub2, h0] using TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (d ⊕ k)) hB_psd Sum.inr
    have hm1 : AEMeasurable (fun x : EuclideanSpace ℝ (d ⊕ k) ↦
        (EuclideanSpace.sumEquivProd x).1) (multivariateGaussian 0 B) := by fun_prop
    have hm2 : AEMeasurable (fun x : EuclideanSpace ℝ (d ⊕ k) ↦
        (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian 0 B) := by fun_prop
    have hmap_prod := (indepFun_iff_map_prod_eq_prod_map_map hm1 hm2).mp hindG
    change (multivariateGaussian 0 B).map EuclideanSpace.sumEquivProd = _
    rw [← hm_fst, ← hm_snd]
    exact hmap_prod
  have hprod_law : (μ₀.prod ν₀).map (EuclideanSpace.sumEquivProd).symm =
      multivariateGaussian 0 B := by
    rw [← hG_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    simp
  have hZ_comp : ∀ n ω, WithLp.toLp 2 (Z n ω) =
      (EuclideanSpace.sumEquivProd).symm (U₀ n ω, E₀ n ω) := by
    intro n ω
    ext x
    cases x <;> rfl
  have hZ_aem : ∀ n, AEMeasurable (fun ω ↦ WithLp.toLp 2 (Z n ω)) P := fun n ↦ by
    have heq : (fun ω ↦ WithLp.toLp 2 (Z n ω)) =
        (EuclideanSpace.sumEquivProd).symm ∘ fun ω ↦ (U₀ n ω, E₀ n ω) := by
      funext ω; exact hZ_comp n ω
    rw [heq]
    exact (EuclideanSpace.sumEquivProd).symm.continuous.measurable.comp_aemeasurable
      ((hU₀_law n).aemeasurable.prodMk (hE₀_law n).aemeasurable)
  have hpair_law : IndepFun (fun ω n ↦ U₀ n ω) (fun ω n ↦ E₀ n ω) P := by
    have hcompU : (fun ω n ↦ U₀ n ω) =
        (fun f : Fin N → EuclideanSpace ℝ d ↦ fun n ↦ f n - WithLp.toLp 2 m) ∘
          (fun ω n ↦ WithLp.toLp 2 (u n ω)) := by
      ext ω n i; simp [U₀]
    rw [hcompU]
    exact hindPair.comp (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).sub measurable_const)
      measurable_id
  have hP_U : P.map (fun ω n ↦ U₀ n ω) = Measure.pi fun _ : Fin N ↦ μ₀ := by
    dsimp only [μ₀]
    rw [hU₀_indep.map_fun_eq_pi_map fun n ↦ (hU₀_law n).aemeasurable]
    simp_rw [(hU₀_law _).map_eq]
  have hP_E : P.map (fun ω n ↦ E₀ n ω) = Measure.pi fun _ : Fin N ↦ ν₀ := by
    dsimp only [ν₀]
    rw [hE₀_indep.map_fun_eq_pi_map fun n ↦ (hE₀_law n).aemeasurable]
    simp_rw [(hE₀_law _).map_eq]
  have hU_aem : AEMeasurable (fun ω n ↦ U₀ n ω) P :=
    AEMeasurable.of_eval fun n ↦ (hU₀_law n).aemeasurable
  have hE_aem : AEMeasurable (fun ω n ↦ E₀ n ω) P :=
    AEMeasurable.of_eval fun n ↦ (hE₀_law n).aemeasurable
  have hP_pair : P.map (fun ω ↦ (fun n ↦ U₀ n ω, fun n ↦ E₀ n ω)) =
      (Measure.pi fun _ : Fin N ↦ μ₀).prod (Measure.pi fun _ : Fin N ↦ ν₀) := by
    rw [← hP_U, ← hP_E]
    exact (indepFun_iff_map_prod_eq_prod_map_map hU_aem hE_aem).mp hpair_law
  have hP_Z : P.map (fun ω n ↦ WithLp.toLp 2 (Z n ω)) =
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 B := by
    let ψ₁ : ((Fin N → EuclideanSpace ℝ d) × (Fin N → EuclideanSpace ℝ k)) →
        (Fin N → EuclideanSpace ℝ d × EuclideanSpace ℝ k) := fun p n ↦ (p.1 n, p.2 n)
    let ψ₂ : (Fin N → EuclideanSpace ℝ d × EuclideanSpace ℝ k) →
        (Fin N → EuclideanSpace ℝ (d ⊕ k)) :=
      fun q n ↦ (EuclideanSpace.sumEquivProd).symm (q n)
    have hψ₁ : Measurable ψ₁ := measurable_pi_iff.mpr fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun n ↦
      (EuclideanSpace.sumEquivProd).symm.continuous.measurable.comp (measurable_pi_apply n)
    have hcomp : (fun ω n ↦ WithLp.toLp 2 (Z n ω)) =
        ψ₂ ∘ (ψ₁ ∘ fun ω ↦ (fun n ↦ U₀ n ω, fun n ↦ E₀ n ω)) := by
      funext ω n; exact hZ_comp n ω
    rw [hcomp,
      ← AEMeasurable.map_map_of_aemeasurable hψ₂.aemeasurable
        (hψ₁.comp_aemeasurable (hU_aem.prodMk hE_aem)),
      ← AEMeasurable.map_map_of_aemeasurable hψ₁.aemeasurable (hU_aem.prodMk hE_aem),
      hP_pair, map_pair_pi_eq_pi_prod,
      Measure.pi_map_pi fun _ ↦
        (EuclideanSpace.sumEquivProd).symm.continuous.measurable.aemeasurable]
    simp_rw [hprod_law]
  have hZ_law : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (Z n ω)) (multivariateGaussian 0 B) P := by
    intro n
    refine ⟨hZ_aem n, ?_⟩
    have hcomp : (fun ω ↦ WithLp.toLp 2 (Z n ω)) =
        (fun x : Fin N → EuclideanSpace ℝ (d ⊕ k) ↦ x n) ∘
          (fun ω m ↦ WithLp.toLp 2 (Z m ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      (AEMeasurable.of_eval hZ_aem), hP_Z, (measurePreserving_eval _ n).map_eq]
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map hZ_aem).mpr ?_, hZ_law⟩
  rw [hP_Z]
  simp_rw [(hZ_law _).map_eq]

/-- Explicit universal constant for the Gaussian sample cross-covariance $L^q$ bound
(`\label{lem:CrossCovarianceBound}`). -/
noncomputable def gaussianCrossCovLqConst (q : ℝ) : ℝ :=
  4 * centeredSampleCovLqConst q + 2 * (gaussianMeanLqConst (2 * q)) ^ 2 + 2

/-- Definitional unfolding of `gaussianCrossCovLqConst`. -/
lemma gaussianCrossCovLqConst_def (q : ℝ) :
    gaussianCrossCovLqConst q =
      4 * centeredSampleCovLqConst q + 2 * (gaussianMeanLqConst (2 * q)) ^ 2 + 2 := by rfl

/-- Strict positivity of `gaussianCrossCovLqConst q` for `0 ≤ q`. -/
lemma gaussianCrossCovLqConst_pos {q : ℝ} (hq : 0 ≤ q) :
    0 < gaussianCrossCovLqConst q := by
  rw [gaussianCrossCovLqConst_def]
  have hc := centeredSampleCovLqConst_pos hq
  positivity

/-- **Gaussian sample cross-covariance $L^q$ bound (`\label{lem:CrossCovarianceBound}`)**:
for independent i.i.d. ensembles $u_1, \dots, u_N \sim \mathcal{N}(m, C)$ and
$\eta_1, \dots, \eta_N \sim \mathcal{N}(0, \Gamma)$ with $N \ge r_2(C) \lor r_2(\Gamma)$ and
$q \ge 1$,
$\|\,\|\widehat{C}_{u\eta}\|_{\mathrm{op}}\,\|_q \le C_{\mathrm{cross}}(q)
(\|C\|_{\mathrm{op}} \lor \|\Gamma\|_{\mathrm{op}})
(\sqrt{r_2(C)/N} \lor \sqrt{r_2(\Gamma)/N})$. -/
theorem eLpNorm_sampleCrossCov_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {u : Fin N → Ω → d → ℝ} {η : Fin N → Ω → k → ℝ}
    {m : d → ℝ} {C : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    (hindU : iIndepFun (fun n ω ↦ WithLp.toLp 2 (u n ω)) P)
    (hindη : iIndepFun (fun n ω ↦ WithLp.toLp 2 (η n ω)) P)
    (hindPair : IndepFun (fun ω n ↦ WithLp.toLp 2 (u n ω))
      (fun ω n ↦ WithLp.toLp 2 (η n ω)) P)
    (hu : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (u n ω))
      (multivariateGaussian (WithLp.toLp 2 m) C) P)
    (hη : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (η n ω)) (multivariateGaussian 0 Γ) P)
    (hC : C.PosSemidef) (hΓ : Γ.PosSemidef)
    (hNC : effectiveDim C ≤ (N : ℝ)) (hNΓ : effectiveDim Γ ≤ (N : ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal
        (gaussianCrossCovLqConst q * max ‖C‖ ‖Γ‖ *
          max (Real.sqrt (effectiveDim C / N)) (Real.sqrt (effectiveDim Γ / N))) := by
  let _ : IsProbabilityMeasure P := hindU.isProbabilityMeasure
  let Z : Fin N → Ω → (d ⊕ k) → ℝ := fun n ω ↦ Sum.elim (u n ω - m) (η n ω)
  let B : Matrix (d ⊕ k) (d ⊕ k) ℝ := Matrix.fromBlocks C 0 0 Γ
  have hB_psd : B.PosSemidef := Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hC, hΓ⟩
  obtain ⟨hZ_indep, hZ_law⟩ := indep_block_sub_mean_multivariateGaussian hindU hindη hindPair hu hη
    hC hΓ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hblock_eq : ∀ ω, sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω) =
      (sampleCov (fun n ↦ Z n ω) - B).toBlocks₁₂ := by
    intro ω
    have hm_inl (i : d) : sampleMean (fun n ↦ Z n ω) (Sum.inl i) =
        sampleMean (fun n ↦ u n ω) i - m i := by
      simp only [sampleMean_apply, Z, Sum.elim_inl, Pi.sub_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
    have hm_inr (j : k) : sampleMean (fun n ↦ Z n ω) (Sum.inr j) =
        sampleMean (fun n ↦ η n ω) j := by
      simp [sampleMean_apply, Z]
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.sub_apply, sampleCrossCov_apply,
      sampleCov_apply, Z, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, hm_inl, hm_inr, B,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sub_zero]
    have hdiff : ∀ n : Fin N, (u n ω i - m i - (sampleMean (fun n ↦ u n ω) i - m i)) =
        u n ω i - sampleMean (fun n ↦ u n ω) i := fun n ↦ by ring
    simp_rw [hdiff]
  have hu_aem : ∀ n, AEMeasurable (fun ω ↦ u n ω) P := fun n ↦
    (WithLp.measurable_ofLp 2 (d → ℝ)).comp_aemeasurable (hu n).aemeasurable
  have hη_aem : ∀ n, AEMeasurable (fun ω ↦ η n ω) P := fun n ↦
    (WithLp.measurable_ofLp 2 (k → ℝ)).comp_aemeasurable (hη n).aemeasurable
  have hf_aes : AEStronglyMeasurable
      (fun ω ↦ ‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖) P := by
    have hcont : Continuous (fun p : (Fin N → d → ℝ) × (Fin N → k → ℝ) ↦
        ‖sampleCrossCov p.1 p.2‖) := by
      refine Continuous.norm (continuous_matrix fun i j ↦ ?_)
      simp only [sampleCrossCov_apply, sampleMean_apply]; fun_prop
    exact (hcont.measurable.comp_aemeasurable
      ((AEMeasurable.of_eval hu_aem).prodMk (AEMeasurable.of_eval hη_aem))).aestronglyMeasurable
  have hpt : ∀ ω, ‖‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖‖ ≤
      ‖sampleCov (fun n ↦ Z n ω) - B‖ := fun ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _), hblock_eq ω]
    exact l2_opNorm_toBlocks₁₂_le _
  have hZ_bd := eLpNorm_sampleCov_sub_le hN hZ_indep hZ_law hB_psd hq
  refine (eLpNorm_mono_real_ae hf_aes (ae_of_all _ hpt)).trans (hZ_bd.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  set s : ℝ := max (Real.sqrt (effectiveDim C / N)) (Real.sqrt (effectiveDim Γ / N))
  have hs_nn : 0 ≤ s := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hs_le_one : s ≤ 1 := by
    refine max_le (Real.sqrt_le_one.mpr (div_le_one_of_le₀ hNC hNpos.le))
      (Real.sqrt_le_one.mpr (div_le_one_of_le₀ hNΓ hNpos.le))
  have hrB_le : effectiveDim B / (N : ℝ) ≤ 2 * s ^ 2 := by
    have h1 : effectiveDim C / (N : ℝ) ≤ s ^ 2 := by
      calc effectiveDim C / (N : ℝ) = Real.sqrt (effectiveDim C / N) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (effectiveDim_nonneg hC) hNpos.le)).symm
        _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    have h2 : effectiveDim Γ / (N : ℝ) ≤ s ^ 2 := by
      calc effectiveDim Γ / (N : ℝ) = Real.sqrt (effectiveDim Γ / N) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (effectiveDim_nonneg hΓ) hNpos.le)).symm
        _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    calc effectiveDim B / (N : ℝ)
        ≤ (effectiveDim C + effectiveDim Γ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (effectiveDim_fromBlocks_diag_le hC hΓ) hNpos.le
      _ = effectiveDim C / (N : ℝ) + effectiveDim Γ / (N : ℝ) := add_div _ _ _
      _ ≤ s ^ 2 + s ^ 2 := add_le_add h1 h2
      _ = 2 * s ^ 2 := by ring
  have hmax_r : max (Real.sqrt (effectiveDim B / N)) (effectiveDim B / N) ≤ 2 * s := by
    refine max_le ?_ ?_
    · calc Real.sqrt (effectiveDim B / N) ≤ Real.sqrt (2 * s ^ 2) := Real.sqrt_le_sqrt hrB_le
        _ = Real.sqrt 2 * s := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hs_nn]
        _ ≤ 2 * s := by
            have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
            exact mul_le_mul_of_nonneg_right hsq2 hs_nn
    · calc effectiveDim B / (N : ℝ) ≤ 2 * s ^ 2 := hrB_le
        _ ≤ 2 * s := by nlinarith
  have hc_le : 2 * centeredSampleCovLqConst q ≤ gaussianCrossCovLqConst q := by
    have hcc : 0 < centeredSampleCovLqConst q := centeredSampleCovLqConst_pos (by linarith)
    rw [gaussianCrossCovLqConst_def]
    linarith [sq_nonneg (gaussianMeanLqConst (2 * q))]
  have hBnorm_le : ‖B‖ ≤ max ‖C‖ ‖Γ‖ := l2_opNorm_fromBlocks_diag_le_max C Γ
  have hcc_nn : 0 ≤ centeredSampleCovLqConst q := (centeredSampleCovLqConst_pos (by linarith)).le
  calc centeredSampleCovLqConst q * ‖B‖ *
          max (Real.sqrt (effectiveDim B / N)) (effectiveDim B / N)
      ≤ centeredSampleCovLqConst q * max ‖C‖ ‖Γ‖ * (2 * s) := by gcongr
    _ = (2 * centeredSampleCovLqConst q) * max ‖C‖ ‖Γ‖ * s := by ring
    _ ≤ gaussianCrossCovLqConst q * max ‖C‖ ‖Γ‖ * s := by gcongr

/-- Linear forecast decomposition of the empirical cross-covariance:
$\widehat{C}_{A u + \xi, \eta} = A \widehat{C}_{u\eta} + \widehat{C}_{\xi\eta}$. -/
theorem sampleCrossCov_linear_forecast_eq {N : ℕ} {d k : Type*} [Fintype d]
    (A : Matrix d d ℝ) (u ξ : Fin N → d → ℝ) (η : Fin N → k → ℝ) :
    sampleCrossCov (fun n ↦ A.mulVec (u n) + ξ n) η =
      A * sampleCrossCov u η + sampleCrossCov ξ η := by
  have hmean : sampleMean (fun n ↦ A.mulVec (u n) + ξ n) =
      A.mulVec (sampleMean u) + sampleMean ξ := by
    rw [sampleMean_add, sampleMean_mulVec]
  ext i j
  simp only [sampleCrossCov_apply, hmean, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply]
  have hdiff (n : Fin N) :
      (A.mulVec (u n) i + ξ n i) - (A.mulVec (sampleMean u) i + sampleMean ξ i) =
        (∑ a : d, A i a * (u n a - sampleMean u a)) + (ξ n i - sampleMean ξ i) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  simp_rw [hdiff, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma sampleCrossCov_smul_left_inv_right {N : ℕ} {d k : Type*} {α : ℝ} (hα : α ≠ 0)
    (u : Fin N → d → ℝ) (η : Fin N → k → ℝ) :
    sampleCrossCov (fun n ↦ α • u n) (fun n ↦ α⁻¹ • η n) = sampleCrossCov u η := by
  have hmU : sampleMean (fun n ↦ α • u n) = α • sampleMean u := by
    ext i; simp [sampleMean_apply, Finset.mul_sum]; ring
  have hmη : sampleMean (fun n ↦ α⁻¹ • η n) = α⁻¹ • sampleMean η := by
    ext j; simp [sampleMean_apply, Finset.mul_sum]; ring
  ext i j
  simp only [sampleCrossCov_apply, hmU, hmη, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (α * u n i - α * sampleMean u i) * (α⁻¹ * η n j - α⁻¹ * sampleMean η j)
      = (α * α⁻¹) * ((u n i - sampleMean u i) * (η n j - sampleMean η j)) := by ring
    _ = (u n i - sampleMean u i) * (η n j - sampleMean η j) := by
        rw [mul_inv_cancel₀ hα, one_mul]

/-- **Scale-invariant Gaussian cross-covariance $L^q$ bound**: avoids dividing by small `‖C‖` or
`‖Γ‖` via optimal rescaling, bounding `‖sampleCrossCov u η‖_q` by
`gaussianCrossCovLqConst q * max (√(‖Γ‖ * C.trace / N)) (√(‖C‖ * Γ.trace / N))`. -/
theorem eLpNorm_sampleCrossCov_scaled_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {u : Fin N → Ω → d → ℝ} {η : Fin N → Ω → k → ℝ}
    {m : d → ℝ} {C : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    (hindU : iIndepFun (fun n ω ↦ WithLp.toLp 2 (u n ω)) P)
    (hindη : iIndepFun (fun n ω ↦ WithLp.toLp 2 (η n ω)) P)
    (hindPair : IndepFun (fun ω n ↦ WithLp.toLp 2 (u n ω))
      (fun ω n ↦ WithLp.toLp 2 (η n ω)) P)
    (hu : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (u n ω))
      (multivariateGaussian (WithLp.toLp 2 m) C) P)
    (hη : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (η n ω)) (multivariateGaussian 0 Γ) P)
    (hC : C.PosSemidef) (hΓ : Γ.PosSemidef)
    (hNC : effectiveDim C ≤ (N : ℝ)) (hNΓ : effectiveDim Γ ≤ (N : ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal
        (gaussianCrossCovLqConst q *
          max (Real.sqrt (‖Γ‖ * C.trace / N)) (Real.sqrt (‖C‖ * Γ.trace / N))) := by
  let _ : IsProbabilityMeasure P := hindU.isProbabilityMeasure
  by_cases hC0 : C = 0
  · subst hC0
    have hUn_ae : ∀ n : Fin N, ∀ᵐ ω ∂P, WithLp.toLp 2 (u n ω) = WithLp.toLp 2 m := fun n ↦ by
      have hmap := (hu n).map_eq
      rw [TauCeti.Probability.multivariateGaussian_zero_right] at hmap
      have hpre : {ω | WithLp.toLp 2 (u n ω) ≠ WithLp.toLp 2 m} =
          (fun ω ↦ WithLp.toLp 2 (u n ω)) ⁻¹' ({WithLp.toLp 2 m}ᶜ) := rfl
      refine ae_iff.mpr ?_
      change P {ω | WithLp.toLp 2 (u n ω) ≠ WithLp.toLp 2 m} = 0
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hu n).aemeasurable
        (measurableSet_singleton _).compl, hmap]
      simp
    have hae : ∀ᵐ ω ∂P, ‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖ = 0 := by
      filter_upwards [ae_all_iff.mpr hUn_ae] with ω hω
      have hconst : (fun n ↦ u n ω) = fun _ ↦ m := by
        funext n; ext i; exact congrArg (fun v : EuclideanSpace ℝ d ↦ v i) (hω n)
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have h0 : sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω) = 0 := by
        ext i j; simp [sampleCrossCov_apply, hconst, sampleMean_apply, inv_mul_cancel_left₀ hNne]
      simp [h0]
    rw [eLpNorm_congr_ae hae]
    simp
  by_cases hΓ0 : Γ = 0
  · subst hΓ0
    have hηn_ae : ∀ n : Fin N, ∀ᵐ ω ∂P, WithLp.toLp 2 (η n ω) = 0 := fun n ↦ by
      have hmap := (hη n).map_eq
      rw [TauCeti.Probability.multivariateGaussian_zero_right] at hmap
      have hpre : {ω | WithLp.toLp 2 (η n ω) ≠ 0} =
          (fun ω ↦ WithLp.toLp 2 (η n ω)) ⁻¹' ({(0 : EuclideanSpace ℝ k)}ᶜ) := rfl
      refine ae_iff.mpr ?_
      change P {ω | WithLp.toLp 2 (η n ω) ≠ 0} = 0
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hη n).aemeasurable
        (measurableSet_singleton _).compl, hmap]
      simp
    have hae : ∀ᵐ ω ∂P, ‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖ = 0 := by
      filter_upwards [ae_all_iff.mpr hηn_ae] with ω hω
      have hconst : (fun n ↦ η n ω) = 0 := by
        funext n; ext j; exact congrArg (fun v : EuclideanSpace ℝ k ↦ v j) (hω n)
      have h0 : sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω) = 0 := by
        ext i j; simp [sampleCrossCov_apply, hconst, sampleMean_apply]
      simp [h0]
    rw [eLpNorm_congr_ae hae]
    simp
  have hCnorm_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
  have hΓnorm_pos : 0 < ‖Γ‖ := norm_pos_iff.mpr hΓ0
  have hsqC_pos : 0 < Real.sqrt ‖C‖ := Real.sqrt_pos.mpr hCnorm_pos
  have hsqΓ_pos : 0 < Real.sqrt ‖Γ‖ := Real.sqrt_pos.mpr hΓnorm_pos
  let α : ℝ := Real.sqrt (Real.sqrt ‖Γ‖ / Real.sqrt ‖C‖)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hsqΓ_pos hsqC_pos)
  let u' : Fin N → Ω → d → ℝ := fun n ω ↦ α • u n ω
  let η' : Fin N → Ω → k → ℝ := fun n ω ↦ α⁻¹ • η n ω
  let C' : Matrix d d ℝ := α ^ 2 • C
  let Γ' : Matrix k k ℝ := (α⁻¹) ^ 2 • Γ
  have hindU' : iIndepFun (fun n ω ↦ WithLp.toLp 2 (u' n ω)) P := by
    have hcomp : (fun n ω ↦ WithLp.toLp 2 (u' n ω)) = fun n ω ↦ α • WithLp.toLp 2 (u n ω) := by
      ext n ω i; simp [u']
    rw [hcomp]
    exact hindU.comp (fun _ z ↦ α • z) (fun _ ↦ by fun_prop)
  have hindη' : iIndepFun (fun n ω ↦ WithLp.toLp 2 (η' n ω)) P := by
    have hcomp : (fun n ω ↦ WithLp.toLp 2 (η' n ω)) =
        fun n ω ↦ α⁻¹ • WithLp.toLp 2 (η n ω) := by
      ext n ω j; simp [η']
    rw [hcomp]
    exact hindη.comp (fun _ z ↦ α⁻¹ • z) (fun _ ↦ by fun_prop)
  have hindPair' : IndepFun (fun ω n ↦ WithLp.toLp 2 (u' n ω))
      (fun ω n ↦ WithLp.toLp 2 (η' n ω)) P := by
    have hcU : (fun ω n ↦ WithLp.toLp 2 (u' n ω)) =
        (fun f : Fin N → EuclideanSpace ℝ d ↦ fun n ↦ α • f n) ∘
          (fun ω n ↦ WithLp.toLp 2 (u n ω)) := by
      ext ω n i; simp [u']
    have hcη : (fun ω n ↦ WithLp.toLp 2 (η' n ω)) =
        (fun g : Fin N → EuclideanSpace ℝ k ↦ fun n ↦ α⁻¹ • g n) ∘
          (fun ω n ↦ WithLp.toLp 2 (η n ω)) := by
      ext ω n j; simp [η']
    rw [hcU, hcη]
    exact hindPair.comp
      (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).const_smul α)
      (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).const_smul α⁻¹)
  have hu' : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (u' n ω))
      (multivariateGaussian (WithLp.toLp 2 (α • m)) C') P := fun n ↦ by
    have hcomp : (fun ω ↦ WithLp.toLp 2 (u' n ω)) =
        (fun z : EuclideanSpace ℝ d ↦ (0 : EuclideanSpace ℝ d) + α • z) ∘
          (fun ω ↦ WithLp.toLp 2 (u n ω)) := by
      ext ω i; simp [u']
    refine ⟨hcomp ▸ (by fun_prop : Measurable fun z : EuclideanSpace ℝ d ↦
        (0 : EuclideanSpace ℝ d) + α • z).comp_aemeasurable (hu n).aemeasurable, ?_⟩
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hu n).aemeasurable,
      (hu n).map_eq, TauCeti.Probability.map_add_smul_multivariateGaussian (WithLp.toLp 2 m) hC 0 α]
    have hsm : (0 : EuclideanSpace ℝ d) + α • WithLp.toLp 2 m = WithLp.toLp 2 (α • m) := by
      ext i; simp
    rw [hsm]
  have hη' : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (η' n ω)) (multivariateGaussian 0 Γ') P := by
    intro n
    have hcomp : (fun ω ↦ WithLp.toLp 2 (η' n ω)) =
        (fun z : EuclideanSpace ℝ k ↦ (0 : EuclideanSpace ℝ k) + α⁻¹ • z) ∘
          (fun ω ↦ WithLp.toLp 2 (η n ω)) := by
      ext ω j; simp [η']
    refine ⟨hcomp ▸ (by fun_prop : Measurable fun z : EuclideanSpace ℝ k ↦
        (0 : EuclideanSpace ℝ k) + α⁻¹ • z).comp_aemeasurable (hη n).aemeasurable, ?_⟩
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hη n).aemeasurable,
      (hη n).map_eq, TauCeti.Probability.map_add_smul_multivariateGaussian 0 hΓ 0 α⁻¹]
    simp [Γ']
  have hC' : C'.PosSemidef := hC.smul (sq_nonneg α)
  have hΓ' : Γ'.PosSemidef := hΓ.smul (sq_nonneg α⁻¹)
  have heffC' : effectiveDim C' = effectiveDim C :=
    effectiveDim_smul_of_pos C (sq_pos_of_pos hα_pos)
  have heffΓ' : effectiveDim Γ' = effectiveDim Γ :=
    effectiveDim_smul_of_pos Γ (sq_pos_of_pos (inv_pos.mpr hα_pos))
  have hbound := eLpNorm_sampleCrossCov_le hN hindU' hindη' hindPair' hu' hη' hC' hΓ'
    (heffC'.symm ▸ hNC) (heffΓ'.symm ▸ hNΓ) hq
  have hcross_eq : (fun ω ↦ ‖sampleCrossCov (fun n ↦ u' n ω) (fun n ↦ η' n ω)‖) =
      fun ω ↦ ‖sampleCrossCov (fun n ↦ u n ω) (fun n ↦ η n ω)‖ := by
    funext ω; rw [sampleCrossCov_smul_left_inv_right hα_pos.ne']
  rw [hcross_eq] at hbound
  have hα2 : α ^ 2 = Real.sqrt ‖Γ‖ / Real.sqrt ‖C‖ :=
    Real.sq_sqrt (div_nonneg hsqΓ_pos.le hsqC_pos.le)
  have hC'_norm : ‖C'‖ = Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ := by
    rw [show C' = α ^ 2 • C from rfl, norm_smul, Real.norm_of_nonneg (sq_nonneg α), hα2,
      div_mul_eq_mul_div, div_eq_iff hsqC_pos.ne']
    calc Real.sqrt ‖Γ‖ * ‖C‖
        = Real.sqrt ‖Γ‖ * (Real.sqrt ‖C‖ * Real.sqrt ‖C‖) := by
          rw [Real.mul_self_sqrt hCnorm_pos.le]
      _ = Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ * Real.sqrt ‖C‖ := by ring
  have hΓ'_norm : ‖Γ'‖ = Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ := by
    rw [show Γ' = (α⁻¹) ^ 2 • Γ from rfl, norm_smul, Real.norm_of_nonneg (sq_nonneg α⁻¹),
      inv_pow, hα2, inv_div, div_mul_eq_mul_div, div_eq_iff hsqΓ_pos.ne']
    calc Real.sqrt ‖C‖ * ‖Γ‖
        = Real.sqrt ‖C‖ * (Real.sqrt ‖Γ‖ * Real.sqrt ‖Γ‖) := by
          rw [Real.mul_self_sqrt hΓnorm_pos.le]
      _ = Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ * Real.sqrt ‖Γ‖ := by ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmax_eq : max ‖C'‖ ‖Γ'‖ *
      max (Real.sqrt (effectiveDim C' / N)) (Real.sqrt (effectiveDim Γ' / N)) =
      max (Real.sqrt (‖Γ‖ * C.trace / N)) (Real.sqrt (‖C‖ * Γ.trace / N)) := by
    rw [hC'_norm, hΓ'_norm, max_self, heffC', heffΓ',
      mul_max_of_nonneg _ _ (mul_nonneg hsqC_pos.le hsqΓ_pos.le)]
    have h1 : Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ * Real.sqrt (effectiveDim C / N) =
        Real.sqrt (‖Γ‖ * C.trace / N) := by
      rw [trace_eq_l2_opNorm_mul_effectiveDim hC]
      calc Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ * Real.sqrt (effectiveDim C / N)
          = Real.sqrt ‖Γ‖ * (Real.sqrt ‖C‖ * Real.sqrt (effectiveDim C / N)) := by ring
        _ = Real.sqrt ‖Γ‖ * Real.sqrt (‖C‖ * (effectiveDim C / N)) := by
            rw [← Real.sqrt_mul hCnorm_pos.le]
        _ = Real.sqrt (‖Γ‖ * (‖C‖ * (effectiveDim C / N))) := by
            rw [← Real.sqrt_mul hΓnorm_pos.le]
        _ = Real.sqrt (‖Γ‖ * (‖C‖ * effectiveDim C) / N) := by congr 1; ring
    have h2 : Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ * Real.sqrt (effectiveDim Γ / N) =
        Real.sqrt (‖C‖ * Γ.trace / N) := by
      rw [trace_eq_l2_opNorm_mul_effectiveDim hΓ]
      calc Real.sqrt ‖C‖ * Real.sqrt ‖Γ‖ * Real.sqrt (effectiveDim Γ / N)
          = Real.sqrt ‖C‖ * (Real.sqrt ‖Γ‖ * Real.sqrt (effectiveDim Γ / N)) := by ring
        _ = Real.sqrt ‖C‖ * Real.sqrt (‖Γ‖ * (effectiveDim Γ / N)) := by
            rw [← Real.sqrt_mul hΓnorm_pos.le]
        _ = Real.sqrt (‖C‖ * (‖Γ‖ * (effectiveDim Γ / N))) := by
            rw [← Real.sqrt_mul hCnorm_pos.le]
        _ = Real.sqrt (‖C‖ * (‖Γ‖ * effectiveDim Γ) / N) := by congr 1; ring
    rw [h1, h2]
  rw [mul_assoc, hmax_eq] at hbound
  exact hbound

end CrossCovarianceBounds

end Papers.arxiv_2308_08751
