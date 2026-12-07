module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "RLS Framework with
   Segmentation of the Forgetting Profile and Low Rank Updates", arXiv:2511.15273,
   https://arxiv.org/abs/2511.15273, DOI: https://doi.org/10.5120/ijca2025925940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import «Papers».arxiv_2511_15273.StatisticalProperties

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Prediction Confidence Intervals, White Gaussian Laws, and Stochastic Witnesses

Formalization of full-model and first-harmonic prediction variance and Chebyshev $3\sigma$
confidence-interval bounds (Section `\label{int}`, Fig. `\label{figcimer2}`), exact Gaussian
law preservation under independent centered Gaussian white noise (Section `\label{reclr}`,
Eq. `\label{yk}`–`\label{yhat}`), non-vacuous Gaussian and Rademacher benchmark witnesses, and the
forgetting-factor $> 1$ sharpness counterexample for *RLS Framework with Segmentation of the
Forgetting Profile and Low Rank Updates* (`arXiv:2511.15273`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.15273»`:

* `variance_rlsPredNoise_le`, `chebyshev_rlsPredNoise`, `chebyshev_sigma_rlsPredNoise`:
  full-regressor prediction variance upper bound $\sigma^2 \lambda_{\min}(A_k)^{-1}
  \|\varphi_k\|_2^2$ and Chebyshev $t\sigma$ confidence-interval tail bounds.
* `firstHarmonicPredNoise`, `integral_firstHarmonicPredNoise_eq`,
  `variance_firstHarmonicPredNoise_le`, `chebyshev_sigma_firstHarmonicPredNoise`:
  first-harmonic signal prediction $\tilde{\varphi}_k^{\mathsf{T}} \theta_k$, unbiasedness,
  sharper variance upper bound $2 \sigma^2 \lambda_{\min}(A_k)^{-1}$ (since
  $\|\tilde{\varphi}_k\|_2^2 = 2$), and $t\sigma$ Chebyshev confidence-interval bound
  (Fig. `\label{figcimer2}`).
* `gaussianWhiteNoiseMeasure`, `gaussianCoordProcess`, `hasLaw_gaussianCoordProcess`,
  `iIndepFun_gaussianCoordProcess`, `isWhiteNoise_of_iIndepFun_hasLaw_gaussian`,
  `isWhiteNoise_gaussianCoordProcess`: canonical bi-infinite i.i.d. centered white Gaussian
  measure on $\mathbb{Z} \to \mathbb{R}$ and white-noise verification.
* `hasGaussianLaw_dotProduct_rlsEstNoise`, `hasGaussianLaw_rlsPredNoise`,
  `hasLaw_rlsPredNoise_gaussianReal`, `hasLaw_firstHarmonicPredNoise_gaussianReal`:
  Gaussian law preservation for linear parameter functionals, full-model predictions, and
  first-harmonic predictions.
* `rls_harmonic_gaussian_benchmark_witness`, `rls_harmonic_rademacher_benchmark_witness`,
  `vecCov_rlsEstNoise_not_le_of_forgetting_gt_one`: non-vacuous `Fin 5` two-harmonic stochastic
  witnesses and sharpness counterexample when forgetting factors exceed `1`.

## Source correspondence

From `LowRank_Arxiv2.tex` (`arXiv:2511.15273`):
* Section `\label{reclr}`, Eq. `\label{yk}`, Eq. `\label{yhat}`, line 326:
  `Papers.«arxiv-2511.15273».gaussianWhiteNoiseMeasure`,
  `Papers.«arxiv-2511.15273».gaussianCoordProcess`,
  `Papers.«arxiv-2511.15273».isWhiteNoise_gaussianCoordProcess`,
  `Papers.«arxiv-2511.15273».hasGaussianLaw_dotProduct_rlsEstNoise`,
  `Papers.«arxiv-2511.15273».hasGaussianLaw_rlsPredNoise`,
  `Papers.«arxiv-2511.15273».hasLaw_rlsPredNoise_gaussianReal`.
* Section `\label{int}`, line 398, Fig. `\label{figcimer2}` (first-harmonic prediction and
  $3\sigma$ confidence interval):
  `Papers.«arxiv-2511.15273».variance_rlsPredNoise_le`,
  `Papers.«arxiv-2511.15273».chebyshev_rlsPredNoise`,
  `Papers.«arxiv-2511.15273».chebyshev_sigma_rlsPredNoise`,
  `Papers.«arxiv-2511.15273».firstHarmonicPredNoise`,
  `Papers.«arxiv-2511.15273».integral_firstHarmonicPredNoise_eq`,
  `Papers.«arxiv-2511.15273».variance_firstHarmonicPredNoise_le`,
  `Papers.«arxiv-2511.15273».chebyshev_sigma_firstHarmonicPredNoise`,
  `Papers.«arxiv-2511.15273».hasLaw_firstHarmonicPredNoise_gaussianReal`.
-/

public section

namespace Papers.arxiv_2511_15273

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ProbabilityTheory ENNReal NNReal

/-! ### Full-Model and First-Harmonic Prediction Confidence Bounds -/

section PredictionConfidence

variable {n Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype n] [DecidableEq n]

/-- **Prediction variance bound**:
$\mathrm{Var}[\hat{y}_k] \le \sigma^2 \lambda_{\min}(A_k)^{-1} \|\varphi_k\|_2^2$. -/
theorem variance_rlsPredNoise_le [Nonempty n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef) :
    Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ] ≤
        σSq * (φ (k : ℤ) ⬝ᵥ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ φ (k : ℤ))) ∧
      σSq * (φ (k : ℤ) ⬝ᵥ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ φ (k : ℤ))) ≤
        σSq * hAk.isHermitian.minEigenvalue⁻¹ * (φ (k : ℤ) ⬝ᵥ φ (k : ℤ)) := by
  simpa only [rlsPredNoise_def] using
    (variance_dotProduct_rlsEstNoise_le φ θ_true hξ hpw hβ0 hβ1 hlam0 hlam1
      hp hm hk hUnits hAk (φ (k : ℤ))).2

/-- **Chebyshev prediction tail bound**: for every threshold $c > 0$,
$\mu\{\omega \mid |\hat{y}_k(\omega) - \varphi_k^{\mathsf{T}} \theta_*| \ge c\}
\le \mathrm{Var}[\hat{y}_k] / c^2 \le
\sigma^2 \lambda_{\min}(A_k)^{-1} \|\varphi_k\|_2^2 / c^2$. -/
theorem chebyshev_rlsPredNoise [Nonempty n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |rlsPredNoise φ θ_true ξ w p m β lam k ω - φ (k : ℤ) ⬝ᵥ θ_true|} ≤
        ENNReal.ofReal (Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ] / c ^ 2) ∧
      ENNReal.ofReal (Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ] / c ^ 2) ≤
        ENNReal.ofReal
          (σSq * hAk.isHermitian.minEigenvalue⁻¹ * (φ (k : ℤ) ⬝ᵥ φ (k : ℤ)) / c ^ 2) := by
  have hmem := memLp_rlsPredNoise φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits
  have hmean := integral_rlsPredNoise_eq φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [hmean] at hcheb
  obtain ⟨hv1, hv2⟩ := variance_rlsPredNoise_le φ θ_true hξ hpw hβ0 hβ1 hlam0 hlam1
    hp hm hk hUnits hAk
  refine ⟨hcheb, ENNReal.ofReal_le_ofReal ?_⟩
  exact div_le_div_of_nonneg_right (hv1.trans hv2) (sq_nonneg c)

/-- **Standard-deviation-multiple Chebyshev confidence bound (cf. Fig. `\label{figcimer2}`)**:
when the prediction variance $v = \mathrm{Var}[\hat{y}_k]$ is positive, the probability of
deviating by at least $t \sqrt{v}$ is at most $1 / t^2$ (for $t = 3$, at most $1 / 9$). -/
theorem chebyshev_sigma_rlsPredNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hv : 0 < Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ])
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t * Real.sqrt Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ] ≤
        |rlsPredNoise φ θ_true ξ w p m β lam k ω - φ (k : ℤ) ⬝ᵥ θ_true|} ≤
      ENNReal.ofReal (1 / t ^ 2) := by
  have hmem := memLp_rlsPredNoise φ θ_true hξ hpw hβ hlam hp hm hk hUnits
  have hmean := integral_rlsPredNoise_eq φ θ_true hξ hpw hβ hlam hp hm hk hUnits
  have hc : 0 < t * Real.sqrt Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ] :=
    mul_pos ht (Real.sqrt_pos.mpr hv)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [hmean, mul_pow, Real.sq_sqrt hv.le] at hcheb
  have heq :
      Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ] /
          (t ^ 2 * Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ]) =
        1 / t ^ 2 := by
    field_simp [hv.ne', ht.ne']
  rwa [heq] at hcheb

/-- First-harmonic prediction $\tilde{\varphi}_k^{\mathsf{T}} \theta_k(\omega)$ under additive
white noise (Section `\label{int}`, line 398, Fig. `\label{figcimer2}`). -/
noncomputable def firstHarmonicPredNoise {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) (ξ : ℤ → Ω → ℝ) (w p m : ℕ) (β lam : ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  firstHarmonicRegressor q (k : ℤ) ⬝ᵥ
    rlsEstNoise (harmonicRegressor q) θ_true ξ w p m β lam k ω

lemma firstHarmonicPredNoise_def {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) (ξ : ℤ → Ω → ℝ) (w p m : ℕ) (β lam : ℝ)
    (k : ℕ) (ω : Ω) :
    firstHarmonicPredNoise q θ_true ξ w p m β lam k ω =
      firstHarmonicRegressor q (k : ℤ) ⬝ᵥ
        rlsEstNoise (harmonicRegressor q) θ_true ξ w p m β lam k ω := by
  unfold firstHarmonicPredNoise; rfl

@[simp, grind =]
lemma firstHarmonicPredNoise_apply {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) (ξ : ℤ → Ω → ℝ) (w p m : ℕ) (β lam : ℝ)
    (k : ℕ) (ω : Ω) :
    firstHarmonicPredNoise q θ_true ξ w p m β lam k ω =
      firstHarmonicRegressor q (k : ℤ) ⬝ᵥ
        rlsEstNoise (harmonicRegressor q) θ_true ξ w p m β lam k ω := by
  unfold firstHarmonicPredNoise; rfl

/-- $L^2$ integrability of `firstHarmonicPredNoise`. -/
theorem memLp_firstHarmonicPredNoise {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k →
      IsUnit (batchInfo (harmonicRegressor q) w p m β lam (s : ℤ))) :
    MemLp (fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω) 2 μ := by
  simp only [firstHarmonicPredNoise_def, dotProduct]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_rlsEstNoise (harmonicRegressor q) θ_true hξ hpw hβ hlam hp hm hk hUnits i).const_mul _

/-- Unbiasedness of the first-harmonic prediction:
$\mathbb{E}[\tilde{\varphi}_k^{\mathsf{T}} \theta_k] = \tilde{\varphi}_k^{\mathsf{T}} \theta_*$. -/
theorem integral_firstHarmonicPredNoise_eq {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k →
      IsUnit (batchInfo (harmonicRegressor q) w p m β lam (s : ℤ))) :
    ∫ ω, firstHarmonicPredNoise q θ_true ξ w p m β lam k ω ∂μ =
      firstHarmonicRegressor q (k : ℤ) ⬝ᵥ θ_true := by
  simp only [firstHarmonicPredNoise_def, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_rlsEstNoise (harmonicRegressor q) θ_true hξ
      hpw hβ hlam hp hm hk hUnits i).const_mul _).integrable one_le_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← vecMean_apply,
    vecMean_rlsEstNoise_eq_true (harmonicRegressor q) θ_true hξ hpw hβ hlam hp hm hk hUnits]

/-- **First-harmonic prediction variance bound (Section `\label{int}`, Fig. `\label{figcimer2}`)**:
since $\|\tilde{\varphi}_k\|_2^2 = 2$, the variance of the first-harmonic prediction satisfies
$\mathrm{Var}[\tilde{\varphi}_k^{\mathsf{T}} \theta_k] \le
\sigma^2 \tilde{\varphi}_k^{\mathsf{T}} A_k^{-1} \tilde{\varphi}_k \le
2 \sigma^2 \lambda_{\min}(A_k)^{-1}$. -/
theorem variance_firstHarmonicPredNoise_le {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k →
      IsUnit (batchInfo (harmonicRegressor q) w p m β lam (s : ℤ)))
    (hAk : (batchInfo (harmonicRegressor q) w p m β lam (k : ℤ)).PosDef) :
    Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ] ≤
        σSq * (firstHarmonicRegressor q (k : ℤ) ⬝ᵥ
          ((batchInfo (harmonicRegressor q) w p m β lam (k : ℤ))⁻¹ *ᵥ
            firstHarmonicRegressor q (k : ℤ))) ∧
      σSq * (firstHarmonicRegressor q (k : ℤ) ⬝ᵥ
          ((batchInfo (harmonicRegressor q) w p m β lam (k : ℤ))⁻¹ *ᵥ
            firstHarmonicRegressor q (k : ℤ))) ≤
        2 * σSq * hAk.isHermitian.minEigenvalue⁻¹ := by
  obtain ⟨_, h1, h2⟩ := variance_dotProduct_rlsEstNoise_le (harmonicRegressor q) θ_true hξ
    hpw hβ0 hβ1 hlam0 hlam1 hp hm hk hUnits hAk (firstHarmonicRegressor q (k : ℤ))
  rw [firstHarmonicRegressor_dotProduct_self] at h2
  refine ⟨by simpa only [firstHarmonicPredNoise_def] using h1, ?_⟩
  linarith

/-- **First-harmonic $t\sigma$ Chebyshev confidence bound (Section `\label{int}`,
Fig. `\label{figcimer2}`)**: when $v_1 = \mathrm{Var}[\tilde{\varphi}_k^{\mathsf{T}} \theta_k] > 0$,
the deviation probability beyond $t\sqrt{v_1}$ is at most $1 / t^2$ (for $t = 3$, at most
$1 / 9$). -/
theorem chebyshev_sigma_firstHarmonicPredNoise {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k →
      IsUnit (batchInfo (harmonicRegressor q) w p m β lam (s : ℤ)))
    (hv : 0 < Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ])
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t * Real.sqrt
          Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ] ≤
        |firstHarmonicPredNoise q θ_true ξ w p m β lam k ω -
          firstHarmonicRegressor q (k : ℤ) ⬝ᵥ θ_true|} ≤
      ENNReal.ofReal (1 / t ^ 2) := by
  have hmem := memLp_firstHarmonicPredNoise q θ_true hξ hpw hβ hlam hp hm hk hUnits
  have hmean := integral_firstHarmonicPredNoise_eq q θ_true hξ hpw hβ hlam hp hm hk hUnits
  have hc : 0 < t * Real.sqrt
      Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ] :=
    mul_pos ht (Real.sqrt_pos.mpr hv)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [hmean, mul_pow, Real.sq_sqrt hv.le] at hcheb
  have heq :
      Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ] /
          (t ^ 2 * Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ]) =
        1 / t ^ 2 := by
    field_simp [hv.ne', ht.ne']
  rwa [heq] at hcheb

end PredictionConfidence

/-! ### White Gaussian Noise and Exact Gaussian Law Preservation -/

section GaussianWhiteNoise

/-- Canonical bi-infinite i.i.d. centered white Gaussian measure on $\mathbb{Z} \to \mathbb{R}$
with coordinate variance `v : ℝ≥0`. -/
noncomputable def gaussianWhiteNoiseMeasure (v : ℝ≥0) : Measure (ℤ → ℝ) :=
  Measure.infinitePi (Function.const ℤ (gaussianReal 0 v))

lemma gaussianWhiteNoiseMeasure_def (v : ℝ≥0) :
    gaussianWhiteNoiseMeasure v = Measure.infinitePi (Function.const ℤ (gaussianReal 0 v)) := by
  unfold gaussianWhiteNoiseMeasure; rfl

instance instIsProbabilityMeasureGaussianWhiteNoiseMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianWhiteNoiseMeasure v) := by
  rw [gaussianWhiteNoiseMeasure_def]
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 v))
  infer_instance

/-- Coordinate Gaussian process $\xi_t(\omega) = \omega(t)$ on $\mathbb{Z} \to \mathbb{R}$. -/
def gaussianCoordProcess (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  ω t

lemma gaussianCoordProcess_def :
    gaussianCoordProcess = fun (t : ℤ) (ω : ℤ → ℝ) ↦ ω t := by
  unfold gaussianCoordProcess; rfl

@[simp, grind =]
lemma gaussianCoordProcess_apply (t : ℤ) (ω : ℤ → ℝ) :
    gaussianCoordProcess t ω = ω t := by
  unfold gaussianCoordProcess; rfl

/-- Each coordinate of `gaussianCoordProcess` has law `gaussianReal 0 v` under
`gaussianWhiteNoiseMeasure v`. -/
theorem hasLaw_gaussianCoordProcess (v : ℝ≥0) (t : ℤ) :
    HasLaw (gaussianCoordProcess t) (gaussianReal 0 v) (gaussianWhiteNoiseMeasure v) := by
  change HasLaw (Function.eval t) (gaussianReal 0 v)
    (Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 v))
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 v) t).hasLaw

/-- The coordinates of `gaussianCoordProcess` are mutually independent under
`gaussianWhiteNoiseMeasure v`. -/
theorem iIndepFun_gaussianCoordProcess (v : ℝ≥0) :
    iIndepFun gaussianCoordProcess (gaussianWhiteNoiseMeasure v) := by
  have hm : ∀ t : ℤ, Measurable (gaussianCoordProcess t) := fun t ↦ measurable_pi_apply t
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  change Measure.map id (Measure.infinitePi (Function.const ℤ (gaussianReal 0 v))) =
    Measure.infinitePi (fun t ↦ (gaussianWhiteNoiseMeasure v).map (gaussianCoordProcess t))
  rw [Measure.map_id]
  congr 1
  funext t
  exact (hasLaw_gaussianCoordProcess v t).map_eq.symm

/-- General white-noise bridge: any mutually independent sequence of centered real Gaussian random
variables $\xi_t \sim \mathcal{N}(0, v)$ forms weak white noise `IsWhiteNoise ξ (v : ℝ) μ`. -/
theorem isWhiteNoise_of_iIndepFun_hasLaw_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ξ : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hξ_ind : iIndepFun ξ μ) (hξ_law : ∀ t : ℤ, HasLaw (ξ t) (gaussianReal 0 v) μ) :
    IsWhiteNoise ξ (v : ℝ) μ := by
  have hL2 : ∀ t : ℤ, MemLp (ξ t) 2 μ := fun t ↦
    (hξ_law t).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hmean : ∀ t : ℤ, ∫ ω, ξ t ω ∂μ = 0 := fun t ↦ by
    rw [(hξ_law t).integral_eq, integral_id_gaussianReal]
  have hvar : ∀ t : ℤ, Var[ξ t; μ] = (v : ℝ) := fun t ↦ by
    rw [(hξ_law t).variance_eq, variance_id_gaussianReal]
  exact ⟨hL2, hmean, hvar, fun t s hts ↦ (hξ_ind.indepFun hts).covariance_eq_zero (hL2 t) (hL2 s)⟩

/-- `gaussianCoordProcess` under `gaussianWhiteNoiseMeasure v` is weak white noise with variance
`(v : ℝ)`. -/
theorem isWhiteNoise_gaussianCoordProcess (v : ℝ≥0) :
    IsWhiteNoise gaussianCoordProcess (v : ℝ) (gaussianWhiteNoiseMeasure v) :=
  isWhiteNoise_of_iIndepFun_hasLaw_gaussian
    (iIndepFun_gaussianCoordProcess v) (hasLaw_gaussianCoordProcess v)

section GaussianEstimation

variable {n Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype n] [DecidableEq n]

omit [IsProbabilityMeasure μ] [Fintype n] [DecidableEq n] in
private lemma hasGaussianLaw_const_add_weighted_noise {w : ℕ} (c : ℝ)
    (a : Fin w → ℝ) {ξ : ℤ → Ω → ℝ}
    (hξ_ind : iIndepFun ξ μ) (hξ_gauss : ∀ t : ℤ, HasGaussianLaw (ξ t) μ) (k : ℤ) :
    HasGaussianLaw (fun ω ↦ c + ∑ j : Fin w, a j * ξ (k - (j.val : ℤ)) ω) μ := by
  let g : Fin w → ℤ := fun j ↦ k - (j.val : ℤ)
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦ Fin.ext (by dsimp [g] at heq; omega)
  have hind_win : iIndepFun (fun j : Fin w ↦ fun ω ↦ ξ (g j) ω) μ := hξ_ind.precomp hg_inj
  have hind_scaled : iIndepFun (fun j : Fin w ↦ fun ω ↦ a j * ξ (g j) ω) μ :=
    hind_win.comp (fun j x ↦ a j * x) fun j ↦ measurable_const_mul (a j)
  have hgauss_scaled : ∀ j : Fin w, HasGaussianLaw (fun ω ↦ a j * ξ (g j) ω) μ := fun j ↦
    (hξ_gauss (g j)).fun_smul (a j)
  have hZ : HasGaussianLaw (fun ω ↦ ∑ j : Fin w, a j * ξ (g j) ω) μ :=
    hind_scaled.hasGaussianLaw_fun_sum hgauss_scaled
  have hZ_law :
      HasLaw (fun ω ↦ ∑ j : Fin w, a j * ξ (g j) ω)
        (gaussianReal (∫ ω, ∑ j : Fin w, a j * ξ (g j) ω ∂μ)
          Var[fun ω ↦ ∑ j : Fin w, a j * ξ (g j) ω; μ].toNNReal) μ :=
    ⟨hZ.aemeasurable, hZ.map_eq_gaussianReal⟩
  exact (gaussianReal_const_add hZ_law c).hasGaussianLaw

omit [IsProbabilityMeasure μ] in
/-- **Gaussianity of linear parameter functionals**: under independent centered Gaussian
innovations $\xi_t$, every linear functional $u^{\mathsf{T}} \theta_k$ has a real Gaussian law. -/
theorem hasGaussianLaw_dotProduct_rlsEstNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_gauss : ∀ t : ℤ, HasGaussianLaw (ξ t) μ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) (u : n → ℝ) :
    HasGaussianLaw (fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω) μ := by
  let a : Fin w → ℝ := fun j ↦
    segWeight p m β lam j.val *
      (u ⬝ᵥ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ φ ((k : ℤ) - (j.val : ℤ))))
  have heq :
      (fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω) =
        fun ω ↦ u ⬝ᵥ θ_true + ∑ j : Fin w, a j * ξ ((k : ℤ) - (j.val : ℤ)) ω := by
    ext ω
    rw [rlsEstNoise_eq_add_inv_mulVec φ θ_true ξ hpw hβ hlam hp hm hk hUnits ω,
      dotProduct_add]
    congr 1
    simp only [a, noiseWindowSum_def, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact hasGaussianLaw_const_add_weighted_noise (u ⬝ᵥ θ_true) a hξ_ind hξ_gauss (k : ℤ)

omit [IsProbabilityMeasure μ] in
/-- **Gaussian distribution of RLS signal prediction (Eq. `\label{yk}`, `\label{yhat}`)**:
under independent zero-mean Gaussian white noise $\xi_t \sim \mathcal{N}(0, v)$, the prediction
$\hat{y}_k$ is exactly Gaussian with mean $\varphi_k^{\mathsf{T}} \theta_*$ and variance
$\mathrm{Var}[\hat{y}_k]$. -/
theorem hasGaussianLaw_rlsPredNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_gauss : ∀ t : ℤ, HasGaussianLaw (ξ t) μ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    HasGaussianLaw (fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω) μ := by
  simpa only [rlsPredNoise_def] using
    hasGaussianLaw_dotProduct_rlsEstNoise φ θ_true hξ_ind hξ_gauss
      hpw hβ hlam hp hm hk hUnits (φ (k : ℤ))

/-- Exact `HasLaw` characterization of `rlsPredNoise` under independent $\mathcal{N}(0, v)$
white noise: `rlsPredNoise ... k` is distributed as
$\mathcal{N}(\varphi_k^{\mathsf{T}} \theta_*, \mathrm{Var}[\hat{y}_k])$. -/
theorem hasLaw_rlsPredNoise_gaussianReal (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {v : ℝ≥0} (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t : ℤ, HasLaw (ξ t) (gaussianReal 0 v) μ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    HasLaw (fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω)
      (gaussianReal (φ (k : ℤ) ⬝ᵥ θ_true)
        Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ].toNNReal) μ := by
  have hwn := isWhiteNoise_of_iIndepFun_hasLaw_gaussian hξ_ind hξ_law
  have hgauss := hasGaussianLaw_rlsPredNoise φ θ_true hξ_ind
    (fun t ↦ (hξ_law t).hasGaussianLaw) hpw hβ hlam hp hm hk hUnits
  have hmean := integral_rlsPredNoise_eq φ θ_true hwn hpw hβ hlam hp hm hk hUnits
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, hmean]

/-- Exact `HasLaw` characterization of `firstHarmonicPredNoise` under independent
$\mathcal{N}(0, v)$ white noise (Section `\label{int}`, Fig. `\label{figcimer2}`). -/
theorem hasLaw_firstHarmonicPredNoise_gaussianReal {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_true : Fin (harmonicDim h) → ℝ) {ξ : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hξ_ind : iIndepFun ξ μ) (hξ_law : ∀ t : ℤ, HasLaw (ξ t) (gaussianReal 0 v) μ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k →
      IsUnit (batchInfo (harmonicRegressor q) w p m β lam (s : ℤ))) :
    HasLaw (fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω)
      (gaussianReal (firstHarmonicRegressor q (k : ℤ) ⬝ᵥ θ_true)
        Var[fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω; μ].toNNReal) μ := by
  have hwn := isWhiteNoise_of_iIndepFun_hasLaw_gaussian hξ_ind hξ_law
  have hgauss : HasGaussianLaw
      (fun ω ↦ firstHarmonicPredNoise q θ_true ξ w p m β lam k ω) μ := by
    simpa only [firstHarmonicPredNoise_def] using
      hasGaussianLaw_dotProduct_rlsEstNoise (harmonicRegressor q) θ_true hξ_ind
        (fun t ↦ (hξ_law t).hasGaussianLaw) hpw hβ hlam hp hm hk hUnits
        (firstHarmonicRegressor q (k : ℤ))
  have hmean := integral_firstHarmonicPredNoise_eq q θ_true hwn hpw hβ hlam hp hm hk hUnits
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, hmean]

end GaussianEstimation

end GaussianWhiteNoise

/-! ### Stochastic Benchmark Witnesses and Forgetting-Factor Sharpness -/

section StochasticWitnesses

/-- Non-vacuous `Fin 5` two-harmonic white Gaussian noise benchmark witness (`h = 1`,
`q = ![π/6, π/3]`, `w = 6`, `p = 1`, `β = 89/100`, `λ = 99/100`, `m = 250`, `0 < v`):
jointly inhabits all stochastic, spectral, Gaussian, and Chebyshev hypotheses on the nontrivial
sample space `ℤ → ℝ`. -/
theorem rls_harmonic_gaussian_benchmark_witness (v : ℝ≥0) (hv : 0 < v)
    (θ_true : Fin 5 → ℝ) (k : ℕ) (hk : 6 ≤ k) :
    let μ := gaussianWhiteNoiseMeasure v
    let ξ := gaussianCoordProcess
    let q : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]
    let φ := harmonicRegressor q
    let w : ℕ := 6
    let p : ℕ := 1
    let m : ℕ := 250
    let β : ℝ := 89 / 100
    let lam : ℝ := 99 / 100
    Nontrivial (ℤ → ℝ) ∧
      IsProbabilityMeasure μ ∧
      IsWhiteNoise ξ (v : ℝ) μ ∧
      ∃ hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef,
        vecMean μ (rlsEstNoise φ θ_true ξ w p m β lam k) = θ_true ∧
        vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) ≤
          (v : ℝ) • (batchInfo φ w p m β lam (k : ℤ))⁻¹ ∧
        ∫ ω, (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ⬝ᵥ
            (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ∂μ ≤
          5 * (v : ℝ) * hAk.isHermitian.minEigenvalue⁻¹ ∧
        HasLaw (fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω)
          (gaussianReal (φ (k : ℤ) ⬝ᵥ θ_true)
            Var[fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω; μ].toNNReal) μ := by
  intro μ ξ q φ w p m β lam
  have hwn := isWhiteNoise_gaussianCoordProcess v
  obtain ⟨_, hinj, hmem, _⟩ := harmonicExcitation_fin_one_witness 0
  have hβ0 : (0 : ℝ) < β := by dsimp [β]; norm_num
  have hβ1 : β ≤ 1 := by dsimp [β]; norm_num
  have hlam0 : (0 : ℝ) < lam := by dsimp [lam]; norm_num
  have hlam1 : lam ≤ 1 := by dsimp [lam]; norm_num
  have hp_ne : p = 0 ∨ β ≠ lam := Or.inr (by dsimp [β, lam]; norm_num)
  have hm_ne : lam ^ m ≠ β ^ p := by
    have hlt : lam ^ m < β ^ p := by
      have hpow : lam ^ m < lam ^ 12 :=
        pow_lt_pow_right_of_lt_one₀ hlam0 (by dsimp [lam]; norm_num) (by dsimp [m]; omega)
      have h12 : lam ^ 12 < β := by dsimp [β, lam]; norm_num
      dsimp only [p]
      rw [pow_one]
      exact hpow.trans h12
    exact hlt.ne
  have _ : 0 < (v : ℝ) := hv
  obtain ⟨hAk, hmean, _, hcov, _, hmse, _⟩ := rls_harmonic_statistical_spec
    (μ := μ) (h := 1) (w := 6) (p := 1) (m := 250) (by decide) (by decide)
    hinj hmem hβ0 hβ1 hlam0 hlam1 hp_ne hm_ne θ_true hwn k (by exact hk : w ≤ k)
  have hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)) :=
    fun s _ _ ↦ (batchInfo_harmonic_posDef (h := 1) (w := 6) (by decide)
      hinj hmem hβ0 hlam0 (s : ℤ)).isUnit
  have hlaw_pred := hasLaw_rlsPredNoise_gaussianReal φ θ_true (iIndepFun_gaussianCoordProcess v)
    (hasLaw_gaussianCoordProcess v) (by decide) hβ0.le hlam0 hp_ne hm_ne
    (by exact hk : w ≤ k) hUnits
  refine ⟨inferInstance, inferInstance, hwn, hAk, hmean, hcov, ?_, hlaw_pred⟩
  simpa only [show (harmonicDim 1 : ℝ) = 5 by norm_num] using hmse

/-- Non-vacuous discrete Rademacher white-noise benchmark witness on `ℤ → Bool` for the `Fin 5`
two-harmonic RLS estimator (`σSq = 1`). -/
theorem rls_harmonic_rademacher_benchmark_witness (θ_true : Fin 5 → ℝ) (k : ℕ) (hk : 6 ≤ k) :
    let μ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let ξ := rademacherCoordProcess
    let q : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]
    let φ := harmonicRegressor q
    let w : ℕ := 6
    let p : ℕ := 1
    let m : ℕ := 250
    let β : ℝ := 89 / 100
    let lam : ℝ := 99 / 100
    Nontrivial (ℤ → Bool) ∧
      IsWhiteNoise ξ 1 μ ∧
      ∃ hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef,
        vecMean μ (rlsEstNoise φ θ_true ξ w p m β lam k) = θ_true ∧
        vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) ≤
          (batchInfo φ w p m β lam (k : ℤ))⁻¹ ∧
        ∫ ω, (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ⬝ᵥ
            (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ∂μ ≤
          5 * hAk.isHermitian.minEigenvalue⁻¹ := by
  intro μ ξ q φ w p m β lam
  have hwn := isWhiteNoise_rademacherCoordProcess
  obtain ⟨_, hinj, hmem, _⟩ := harmonicExcitation_fin_one_witness 0
  have hβ0 : (0 : ℝ) < β := by dsimp [β]; norm_num
  have hβ1 : β ≤ 1 := by dsimp [β]; norm_num
  have hlam0 : (0 : ℝ) < lam := by dsimp [lam]; norm_num
  have hlam1 : lam ≤ 1 := by dsimp [lam]; norm_num
  have hp_ne : p = 0 ∨ β ≠ lam := Or.inr (by dsimp [β, lam]; norm_num)
  have hm_ne : lam ^ m ≠ β ^ p := by
    have hlt : lam ^ m < β ^ p := by
      have hpow : lam ^ m < lam ^ 12 :=
        pow_lt_pow_right_of_lt_one₀ hlam0 (by dsimp [lam]; norm_num) (by dsimp [m]; omega)
      have h12 : lam ^ 12 < β := by dsimp [β, lam]; norm_num
      dsimp only [p]
      rw [pow_one]
      exact hpow.trans h12
    exact hlt.ne
  obtain ⟨hAk, hmean, _, hcov, _, hmse, _⟩ := rls_harmonic_statistical_spec
    (μ := μ) (h := 1) (w := 6) (p := 1) (m := 250) (by decide) (by decide)
    hinj hmem hβ0 hβ1 hlam0 hlam1 hp_ne hm_ne θ_true hwn k (by exact hk : w ≤ k)
  refine ⟨inferInstance, hwn, hAk, hmean, ?_, ?_⟩
  · simpa only [one_smul] using hcov
  · simpa only [show (harmonicDim 1 : ℝ) = 5 by norm_num, mul_one] using hmse

/-- Sharpness counterexample when forgetting factors exceed `1`: at `w = 3`, `p = 1`, `m = 1`,
`β = 2`, `lam = 3`, with constant regressor `φ _ _ = 1` on `Fin 1` and unit white Gaussian noise,
all RLS invertibility hypotheses hold, yet $w_j^2 > w_j$ causes `weightedSqGram > batchInfo` and
violates the covariance upper bound $\mathrm{Cov}(\theta_k) \preceq \sigma^2 A_k^{-1}$. -/
theorem vecCov_rlsEstNoise_not_le_of_forgetting_gt_one (θ_true : Fin 1 → ℝ)
    (k : ℕ) (hk : 3 ≤ k) :
    let μ := gaussianWhiteNoiseMeasure 1
    let ξ := gaussianCoordProcess
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let w : ℕ := 3
    let p : ℕ := 1
    let m : ℕ := 1
    let β : ℝ := 2
    let lam : ℝ := 3
    ¬ (vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) ≤
        (1 : ℝ) • (batchInfo φ w p m β lam (k : ℤ))⁻¹) := by
  intro μ ξ φ w p m β lam hle
  have hwn : IsWhiteNoise ξ (1 : ℝ) μ := by
    simpa only [NNReal.coe_one] using isWhiteNoise_gaussianCoordProcess 1
  have hw0 : segWeight p m β lam 0 = 1 := segWeight_zero p m β lam
  have hw1 : segWeight p m β lam 1 = 2 := by
    rw [segWeight_of_le β lam (by decide : 1 ≤ p), pow_one]
  have hw2 : segWeight p m β lam 2 = 9 := by
    rw [segWeight_of_gt β lam (by decide : p < 2)]
    dsimp [m, p, lam]
    norm_num
  have hA_val : ∀ s : ℤ, batchInfo φ w p m β lam s 0 0 = 12 := fun s ↦ by
    rw [batchInfo_apply, Fin.sum_univ_three]
    simp only [φ, mul_one, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hw0, hw1, hw2]
    norm_num
  have hA_unit : ∀ s : ℤ, IsUnit (batchInfo φ w p m β lam s) := fun s ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hA_val s]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hW_val : weightedSqGram φ w p m β lam (k : ℤ) 0 0 = 86 := by
    rw [weightedSqGram_apply, Fin.sum_univ_three]
    simp only [φ, mul_one, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hw0, hw1, hw2]
    norm_num
  have hinv_val : (batchInfo φ w p m β lam (k : ℤ))⁻¹ 0 0 = 1 / 12 := by
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (Matrix.mul_nonsing_inv (batchInfo φ w p m β lam (k : ℤ))
        ((Matrix.isUnit_iff_isUnit_det _).mp (hA_unit (k : ℤ))))
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      hA_val (k : ℤ)] at hmul
    linarith
  have hcov_eq := vecCov_rlsEstNoise_eq φ θ_true hwn (by decide : p + 2 ≤ w)
    (by dsimp [β]; norm_num) (by dsimp [lam]; norm_num) (Or.inr (by dsimp [β, lam]; norm_num))
    (by dsimp [m, p, β, lam]; norm_num) hk (fun s _ _ ↦ hA_unit (s : ℤ))
  have hcov_val : vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) 0 0 = 86 / 144 := by
    rw [hcov_eq, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.mul_apply, Fin.sum_univ_one, hinv_val, hW_val]
    norm_num
  have hpos := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg ![1]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, mul_one, one_mul] at hpos
  rw [hinv_val, hcov_val] at hpos
  norm_num at hpos

end StochasticWitnesses

end Papers.arxiv_2511_15273
