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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import «Papers».arxiv_2511_15273.SegmentedRLS

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Statistical Properties and Spectral Conditioning of Segmented-Profile RLS

Formalization of the stochastic observation model, unbiasedness, estimation error covariance,
spectral eigenvalue-inverse variance bounds, mean-square error bounds, and forgetting-profile
spectral conditioning comparisons for the segmented-profile RLS estimator from Sections
`\label{win}`, `\label{fp}`, and `\label{reclr}` of *RLS Framework with Segmentation of the
Forgetting Profile and Low Rank Updates* (`arXiv:2511.15273`).

Under the linear measurement model $y_k(\omega) = \varphi_k^{\mathsf{T}} \theta_* + \xi_k(\omega)$
with deterministic regressors $\varphi_k \in \mathbb{R}^n$ and zero-mean white noise $\xi_k$ of
variance $\sigma^2$, the exact sliding-window WLS initialization gives $\theta_k(\omega) - \theta_*
= A_k^{-1} \sum_{j=0}^{w-1} w_j \xi_{k-j}(\omega) \varphi_{k-j}$ for all $k \ge w$. Consequently:
1. the estimator is unbiased ($\mathbb{E}[\theta_k] = \theta_*$, $\mathbb{E}[\hat{y}_k] =
   \varphi_k^{\mathsf{T}} \theta_*$), while arbitrary deterministic initializations $\theta_w$ incur
   exponentially decaying bias $\lambda^{k-w} A_k^{-1} A_w (\theta_w - \theta_*)$,
2. its exact covariance matrix $\sigma^2 A_k^{-1} (\sum_{j<w} w_j^2 \varphi_{k-j}
   \varphi_{k-j}^{\mathsf{T}}) A_k^{-1}$ is Loewner-dominated by $\sigma^2 A_k^{-1}$ whenever
   $0 \le \beta \le 1$ and $0 < \lambda \le 1$,
3. directional and eigenvector variances and trace MSE scale with $\sigma^2
\lambda_{\min}(A_k)^{-1}$
   and improve monotonically when larger forgetting factors increase $A_k$ in Loewner order, and
4. the segmented profile prevents the severe ill-conditioning of pure rapid exponential forgetting
   by bounding $\lambda_{\min}(A_k)^{-1}$ and the Euclidean condition number
   $\kappa_2(A_k) = \|A_k\| \|A_k^{-1}\| = \lambda_{\max}(A_k) / \lambda_{\min}(A_k)$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.15273»`:

* `signalModel`, `noiseWindowSum`, `weightedSqGram`, `isSymm_weightedSqGram`,
  `posSemidef_weightedSqGram`, `weightedSqGram_le_batchInfo`, `smul_batchInfo_le_weightedSqGram`,
  `batchRhs_signalModel_eq`: additive noise signal model $y_k = \varphi_k^{\mathsf{T}} \theta_* +
  \xi_k$, weighted window noise sum $\eta_k$, and squared-weight Gram matrix $W_k$.
* `rlsEstNoise`, `rlsEstNoiseInit`, `rlsPredNoise`, `rlsEstNoise_eq_add_inv_mulVec`,
  `rlsEstNoiseInit_sub_true`: stochastic RLS parameter estimators, model predictions, and exact
  error decompositions.
* `memLp_noiseWindowSum`, `vecMean_noiseWindowSum_eq_zero`, `vecCov_noiseWindowSum_eq`,
  `memLp_rlsEstNoise`, `memLp_rlsEstNoiseInit`, `memLp_rlsPredNoise`,
  `vecMean_rlsEstNoise_eq_true`, `integral_rlsPredNoise_eq`, `vecMean_rlsEstNoiseInit_sub_true`:
  $L^2$ integrability, unbiasedness of the exact-initialized RLS estimator/predictor, and
  exponential initial-bias decay $\lambda^{k-w}$.
* `vecCov_rlsEstNoise_eq`, `vecCov_rlsEstNoise_le`, `smul_inv_batchInfo_le_vecCov_rlsEstNoise`:
  exact white-noise covariance, Loewner upper bound
  $\mathrm{Cov}(\theta_k) \preceq \sigma^2 A_k^{-1}$, and lower sandwich.
* `variance_dotProduct_rlsEstNoise_eq`, `variance_dotProduct_rlsEstNoise_le`,
  `variance_dotProduct_eigenvector_rlsEstNoise_bounds`,
  `integral_normSq_rlsEstNoise_sub_true_le`: directional variance, eigenvector variance
  proportionality, and MSE trace bounds.
* `batchInfo_inv_le_of_param_le`, `maxEigenvalue_batchInfo_harmonic_le`, `condNumber_batchInfo_eq`,
  `condNumber_batchInfo_le_of_weight_ge`, `variance_dotProduct_rlsEstNoise_le_of_param_le`:
  forgetting-factor Loewner monotonicity, harmonic maximum eigenvalue bound, Euclidean condition
  number formula and uniform-weight bound, and directional variance monotonicity.
* `rls_harmonic_statistical_spec`, `rapid_vs_segmented_conditioning_witness`: global
  multi-harmonic stochastic theorem and concrete `Fin 3` conditioning witness comparing segmented
  forgetting against rapid exponential forgetting.

## Source correspondence

From `LowRank_Arxiv2.tex` (`arXiv:2511.15273`):
* Section `\label{reclr}`, Eq. `\label{yk}` and Eq. `\label{yhat}`:
  `Papers.«arxiv-2511.15273».signalModel`, `Papers.«arxiv-2511.15273».rlsPredNoise`.
* Section `\label{reclr}` (line 350, unbiasedness):
  `Papers.«arxiv-2511.15273».vecMean_rlsEstNoise_eq_true`,
  `Papers.«arxiv-2511.15273».integral_rlsPredNoise_eq`.
* Section `\label{win}` (Item 5, initial-condition bias decay):
  `Papers.«arxiv-2511.15273».vecMean_rlsEstNoiseInit_sub_true`.
* Section `\label{reclr}` (line 351) and Sections `\label{fp}`–`\label{win}` (eigenvalue-inverse
  variance and conditioning comparison): `Papers.«arxiv-2511.15273».vecCov_rlsEstNoise_le`,
  `Papers.«arxiv-2511.15273».variance_dotProduct_rlsEstNoise_le`,
  `Papers.«arxiv-2511.15273».variance_dotProduct_eigenvector_rlsEstNoise_bounds`,
  `Papers.«arxiv-2511.15273».integral_normSq_rlsEstNoise_sub_true_le`,
  `Papers.«arxiv-2511.15273».batchInfo_inv_le_of_param_le`,
  `Papers.«arxiv-2511.15273».maxEigenvalue_batchInfo_harmonic_le`,
  `Papers.«arxiv-2511.15273».condNumber_batchInfo_eq`,
  `Papers.«arxiv-2511.15273».condNumber_batchInfo_le_of_weight_ge`,
  `Papers.«arxiv-2511.15273».variance_dotProduct_rlsEstNoise_le_of_param_le`,
  `Papers.«arxiv-2511.15273».rapid_vs_segmented_conditioning_witness`.
-/

public section

namespace Papers.arxiv_2511_15273

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ProbabilityTheory ENNReal NNReal

/-! ### Additive Noise Signal Model and Deterministic Window Decomposition -/

section NoiseModel

/-- Linear additive-noise measurement model $y_k(\omega) = \varphi_k^{\mathsf{T}} \theta_* +
\xi_k(\omega)$ from Eq. `\label{yk}`. -/
def signalModel {n Ω : Type*} [Fintype n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) : ℝ :=
  φ k ⬝ᵥ θ_true + ξ k ω

lemma signalModel_def {n Ω : Type*} [Fintype n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) :
    signalModel φ θ_true ξ k ω = φ k ⬝ᵥ θ_true + ξ k ω := by
  unfold signalModel; rfl

@[simp, grind =]
lemma signalModel_apply {n Ω : Type*} [Fintype n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) :
    signalModel φ θ_true ξ k ω = φ k ⬝ᵥ θ_true + ξ k ω := by
  unfold signalModel; rfl

/-- Weighted sliding-window noise vector $\eta_k(\omega) = \sum_{j=0}^{w-1} w_j \xi_{k-j}(\omega)
\varphi_{k-j}$. -/
def noiseWindowSum {n Ω : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) : n → ℝ :=
  ∑ j : Fin w, (segWeight p m β lam j.val * ξ (k - (j.val : ℤ)) ω) • φ (k - (j.val : ℤ))

lemma noiseWindowSum_def {n Ω : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) :
    noiseWindowSum φ w p m β lam ξ k ω =
      ∑ j : Fin w, (segWeight p m β lam j.val * ξ (k - (j.val : ℤ)) ω) • φ (k - (j.val : ℤ)) := by
  unfold noiseWindowSum; rfl

@[simp, grind =]
lemma noiseWindowSum_apply {n Ω : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) (i : n) :
    noiseWindowSum φ w p m β lam ξ k ω i =
      ∑ j : Fin w, segWeight p m β lam j.val * ξ (k - (j.val : ℤ)) ω *
        φ (k - (j.val : ℤ)) i := by
  rw [noiseWindowSum_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]

/-- Squared-weight Gram matrix $W_k = \sum_{j=0}^{w-1} w_j^2 \varphi_{k-j}
\varphi_{k-j}^{\mathsf{T}}$ governing white-noise covariance of $\eta_k$. -/
def weightedSqGram {n : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    Matrix n n ℝ :=
  ∑ j : Fin w, (segWeight p m β lam j.val) ^ 2 •
    Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ)))

lemma weightedSqGram_def {n : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    weightedSqGram φ w p m β lam k =
      ∑ j : Fin w, (segWeight p m β lam j.val) ^ 2 •
        Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
  unfold weightedSqGram; rfl

@[simp, grind =]
lemma weightedSqGram_apply {n : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (i l : n) :
    weightedSqGram φ w p m β lam k i l =
      ∑ j : Fin w, (segWeight p m β lam j.val) ^ 2 *
        (φ (k - (j.val : ℤ)) i * φ (k - (j.val : ℤ)) l) := by
  simp [weightedSqGram_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

lemma isSymm_weightedSqGram {n : Type*} (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    (weightedSqGram φ w p m β lam k).IsSymm := by
  ext i l
  simp only [Matrix.transpose_apply, weightedSqGram_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem posSemidef_weightedSqGram {n : Type*} [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    (β lam : ℝ) (k : ℤ) :
    (weightedSqGram φ w p m β lam k).PosSemidef := by
  rw [weightedSqGram_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul (sq_nonneg _)

/-- Loewner dominance $W_k \preceq A_k$ whenever $0 \le \beta \le 1$ and $0 \le \lambda \le 1$. -/
theorem weightedSqGram_le_batchInfo {n : Type*} [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (k : ℤ) :
    weightedSqGram φ w p m β lam k ≤ batchInfo φ w p m β lam k := by
  rw [Matrix.le_iff]
  have hdiff : batchInfo φ w p m β lam k - weightedSqGram φ w p m β lam k =
      ∑ j : Fin w, (segWeight p m β lam j.val - (segWeight p m β lam j.val) ^ 2) •
        Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp only [batchInfo_def, weightedSqGram_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hdiff]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦ ?_
  have hw0 := segWeight_nonneg hβ0 hlam0 (p := p) (m := m) j.val
  have hw1 := segWeight_le_one hβ0 hβ1 hlam0 hlam1 (p := p) (m := m) j.val
  have hnonneg : 0 ≤ segWeight p m β lam j.val - (segWeight p m β lam j.val) ^ 2 := by
    nlinarith
  exact (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul hnonneg

/-- Loewner lower bound $c A_k \preceq W_k$ whenever every window weight satisfies
$c \le w_j$ and $0 \le c$. -/
theorem smul_batchInfo_le_weightedSqGram {n : Type*} [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β lam c : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    (hc_le : ∀ j : Fin w, c ≤ segWeight p m β lam j.val) (k : ℤ) :
    c • batchInfo φ w p m β lam k ≤ weightedSqGram φ w p m β lam k := by
  rw [Matrix.le_iff]
  have hdiff : weightedSqGram φ w p m β lam k - c • batchInfo φ w p m β lam k =
      ∑ j : Fin w, ((segWeight p m β lam j.val) ^ 2 - c * segWeight p m β lam j.val) •
        Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp only [weightedSqGram_def, batchInfo_def, Finset.smul_sum, smul_smul,
      ← Finset.sum_sub_distrib, sub_smul]
  rw [hdiff]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦ ?_
  have hw0 := segWeight_nonneg hβ hlam (p := p) (m := m) j.val
  have hnonneg : 0 ≤ (segWeight p m β lam j.val) ^ 2 - c * segWeight p m β lam j.val := by
    nlinarith [hc_le j]
  exact (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul hnonneg

section RLSNoiseDefs

variable {n Ω : Type*} [Fintype n]

/-- Exact signal-plus-noise normal-equation vector decomposition
$b_k(\omega) = A_k \theta_* + \eta_k(\omega)$. -/
theorem batchRhs_signalModel_eq (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℤ) (ω : Ω) :
    batchRhs φ (fun t ↦ signalModel φ θ_true ξ t ω) w p m β lam k =
      batchInfo φ w p m β lam k *ᵥ θ_true + noiseWindowSum φ w p m β lam ξ k ω := by
  ext i
  simp only [Pi.add_apply, batchRhs_apply, signalModel_apply, noiseWindowSum_apply, Matrix.mulVec,
    batchInfo_apply, dotProduct, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable [DecidableEq n]

/-- Segmented-profile RLS parameter estimator under additive noise $\xi$, initialized at the exact
sliding-window solution $\Gamma_w = A_w^{-1}$ and $\theta_w(\omega) = A_w^{-1} b_w(\omega)$. -/
noncomputable def rlsEstNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) : n → ℝ :=
  let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
  let y := fun t ↦ signalModel φ θ_true ξ t ω
  rlsEstimate φ y w p m β lam Γw (Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)) k

lemma rlsEstNoise_def (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) :
    rlsEstNoise φ θ_true ξ w p m β lam k ω =
      let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
      let y := fun t ↦ signalModel φ θ_true ξ t ω
      rlsEstimate φ y w p m β lam Γw (Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)) k := by
  unfold rlsEstNoise; rfl

@[simp, grind =]
lemma rlsEstNoise_apply (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) (i : n) :
    rlsEstNoise φ θ_true ξ w p m β lam k ω i =
      let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
      let y := fun t ↦ signalModel φ θ_true ξ t ω
      rlsEstimate φ y w p m β lam Γw (Γw *ᵥ batchRhs φ y w p m β lam (w : ℤ)) k i := by
  unfold rlsEstNoise; rfl

/-- Segmented-profile RLS parameter estimator under additive noise $\xi$ with deterministic
initial estimate $\theta_w$ and exact initial gain $\Gamma_w = A_w^{-1}$. -/
noncomputable def rlsEstNoiseInit (φ : ℤ → n → ℝ) (θ_true θw : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) : n → ℝ :=
  let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
  rlsEstimate φ (fun t ↦ signalModel φ θ_true ξ t ω) w p m β lam Γw θw k

lemma rlsEstNoiseInit_def (φ : ℤ → n → ℝ) (θ_true θw : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) :
    rlsEstNoiseInit φ θ_true θw ξ w p m β lam k ω =
      let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
      rlsEstimate φ (fun t ↦ signalModel φ θ_true ξ t ω) w p m β lam Γw θw k := by
  unfold rlsEstNoiseInit; rfl

@[simp, grind =]
lemma rlsEstNoiseInit_apply (φ : ℤ → n → ℝ) (θ_true θw : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) (i : n) :
    rlsEstNoiseInit φ θ_true θw ξ w p m β lam k ω i =
      let Γw := (batchInfo φ w p m β lam (w : ℤ))⁻¹
      rlsEstimate φ (fun t ↦ signalModel φ θ_true ξ t ω) w p m β lam Γw θw k i := by
  unfold rlsEstNoiseInit; rfl

/-- Stochastic RLS signal prediction $\hat{y}_k(\omega) = \varphi_k^{\mathsf{T}}
\theta_k(\omega)$ from Eq. `\label{yhat}`. -/
noncomputable def rlsPredNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  φ (k : ℤ) ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω

lemma rlsPredNoise_def (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) :
    rlsPredNoise φ θ_true ξ w p m β lam k ω =
      φ (k : ℤ) ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω := by
  unfold rlsPredNoise; rfl

@[simp, grind =]
lemma rlsPredNoise_apply (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    (w p m : ℕ) (β lam : ℝ) (k : ℕ) (ω : Ω) :
    rlsPredNoise φ θ_true ξ w p m β lam k ω =
      φ (k : ℤ) ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω := by
  unfold rlsPredNoise; rfl

/-- Exact error identity for `rlsEstNoise`: for every $k \ge w$,
$\theta_k(\omega) = \theta_* + A_k^{-1} \eta_k(\omega)$. -/
theorem rlsEstNoise_eq_add_inv_mulVec (φ : ℤ → n → ℝ) (θ_true : n → ℝ) (ξ : ℤ → Ω → ℝ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) (ω : Ω) :
    rlsEstNoise φ θ_true ξ w p m β lam k ω =
      θ_true + (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω := by
  have hspec := rls_exact_wls_induction φ (fun t ↦ signalModel φ θ_true ξ t ω)
    hpw hβ hlam hp hm hk hUnits
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hUnits k hk le_rfl)
  rw [rlsEstNoise_def, hspec.2.1, batchRhs_signalModel_eq, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact affine error decomposition for deterministic initial condition $\theta_w$:
$\theta_k(\omega) - \theta_* = \lambda^{k-w} A_k^{-1} A_w (\theta_w - \theta_*) +
A_k^{-1} \eta_k(\omega) - \lambda^{k-w} A_k^{-1} \eta_w(\omega)$. -/
theorem rlsEstNoiseInit_sub_true (φ : ℤ → n → ℝ) (θ_true θw : n → ℝ) (ξ : ℤ → Ω → ℝ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) (ω : Ω) :
    rlsEstNoiseInit φ θ_true θw ξ w p m β lam k ω - θ_true =
      (lam ^ (k - w)) •
          ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
            (batchInfo φ w p m β lam (w : ℤ) *ᵥ (θw - θ_true))) +
        ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω -
          (lam ^ (k - w)) •
            ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
              noiseWindowSum φ w p m β lam ξ (w : ℤ) ω)) := by
  have hspec := rls_induction_spec φ (fun t ↦ signalModel φ θ_true ξ t ω)
    hpw hβ hlam hp hm θw hk hUnits
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hUnits k hk le_rfl)
  rw [rlsEstNoiseInit_def, hspec.2.2, batchRhs_signalModel_eq, batchRhs_signalModel_eq,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hres :
      batchInfo φ w p m β lam (w : ℤ) *ᵥ θw -
          (batchInfo φ w p m β lam (w : ℤ) *ᵥ θ_true +
            noiseWindowSum φ w p m β lam ξ (w : ℤ) ω) =
        batchInfo φ w p m β lam (w : ℤ) *ᵥ (θw - θ_true) -
          noiseWindowSum φ w p m β lam ξ (w : ℤ) ω := by
    rw [Matrix.mulVec_sub]
    abel
  rw [hres, Matrix.mulVec_sub, smul_sub]
  abel

end RLSNoiseDefs

end NoiseModel

/-! ### Unbiasedness, White-Noise Covariance, Spectral Bounds, and Chebyshev Tails -/

section WhiteNoiseMoments

variable {n Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma noiseWindowSum_coord_eq (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    (ξ : ℤ → Ω → ℝ) (k : ℤ) (i : n) :
    (fun ω ↦ noiseWindowSum φ w p m β lam ξ k ω i) =
      fun ω ↦ ∑ j : Fin w, (segWeight p m β lam j.val * φ (k - (j.val : ℤ)) i) *
        ξ (k - (j.val : ℤ)) ω := by
  ext ω
  rw [noiseWindowSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

omit [IsProbabilityMeasure μ] in
/-- Every coordinate of `noiseWindowSum` belongs to $L^2(\mu)$ under weak white noise. -/
theorem memLp_noiseWindowSum (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) (k : ℤ) (i : n) :
    MemLp (fun ω ↦ noiseWindowSum φ w p m β lam ξ k ω i) 2 μ := by
  rw [noiseWindowSum_coord_eq]
  exact memLp_finsetSum Finset.univ fun j _ ↦
    (hξ.memLp (k - (j.val : ℤ))).const_mul _

/-- Expectation vector of `noiseWindowSum` vanishes identically under weak white noise. -/
theorem vecMean_noiseWindowSum_eq_zero (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) (k : ℤ) :
    vecMean μ (noiseWindowSum φ w p m β lam ξ k) = 0 := by
  ext i
  rw [vecMean_apply, noiseWindowSum_coord_eq,
    integral_finsetSum Finset.univ fun j _ ↦
      ((hξ.memLp (k - (j.val : ℤ))).const_mul _).integrable one_le_two]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, hξ.integral_eq_zero, mul_zero]

/-- Exact covariance matrix $\mathrm{Cov}(\eta_k) = \sigma^2 W_k$ under weak white noise. -/
theorem vecCov_noiseWindowSum_eq (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) (k : ℤ) :
    vecCov μ (noiseWindowSum φ w p m β lam ξ k) = σSq • weightedSqGram φ w p m β lam k := by
  ext i l
  rw [vecCov_apply, Matrix.smul_apply, weightedSqGram_apply, smul_eq_mul,
    noiseWindowSum_coord_eq, noiseWindowSum_coord_eq,
    covariance_fun_sum_fun_sum
      (fun j ↦ (hξ.memLp _).const_mul _) (fun j ↦ (hξ.memLp _).const_mul _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_eq_single j₁]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hξ.memLp _).aemeasurable, hξ.variance_eq]
    ring
  · intro j₂ _ hne
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hξ.cov_eq_zero (fun hsub ↦ hne (Fin.ext (by omega)).symm), mul_zero, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j₁) hj

variable [Fintype n] [DecidableEq n]

/-- Every coordinate of `rlsEstNoise` belongs to $L^2(\mu)$ under weak white noise. -/
theorem memLp_rlsEstNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) (i : n) :
    MemLp (fun ω ↦ rlsEstNoise φ θ_true ξ w p m β lam k ω i) 2 μ := by
  have heq :
      (fun ω ↦ rlsEstNoise φ θ_true ξ w p m β lam k ω i) =
        fun ω ↦ θ_true i +
          ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω) i := by
    ext ω
    rw [rlsEstNoise_eq_add_inv_mulVec φ θ_true ξ hpw hβ hlam hp hm hk hUnits ω, Pi.add_apply]
  rw [heq]
  exact (memLp_const _).add
    (memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ)) i)

/-- Every coordinate of `rlsEstNoiseInit` belongs to $L^2(\mu)$ under weak white noise. -/
theorem memLp_rlsEstNoiseInit (φ : ℤ → n → ℝ) (θ_true θw : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) (i : n) :
    MemLp (fun ω ↦ rlsEstNoiseInit φ θ_true θw ξ w p m β lam k ω i) 2 μ := by
  have heq :
      (fun ω ↦ rlsEstNoiseInit φ θ_true θw ξ w p m β lam k ω i) =
        fun ω ↦ (θ_true i + (lam ^ (k - w)) *
            ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
              (batchInfo φ w p m β lam (w : ℤ) *ᵥ (θw - θ_true))) i) +
          (((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω) i -
            (lam ^ (k - w)) * ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
              noiseWindowSum φ w p m β lam ξ (w : ℤ) ω) i) := by
    ext ω
    have hsub := congrFun
      (rlsEstNoiseInit_sub_true φ θ_true θw ξ hpw hβ hlam hp hm hk hUnits ω) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub
    linarith
  rw [heq]
  exact (memLp_const _).add
    ((memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ)) i).sub
      ((memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ (w : ℤ)) i).const_mul _))

/-- The stochastic RLS prediction `rlsPredNoise` belongs to $L^2(\mu)$. -/
theorem memLp_rlsPredNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    MemLp (fun ω ↦ rlsPredNoise φ θ_true ξ w p m β lam k ω) 2 μ := by
  simp only [rlsPredNoise_def, dotProduct]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_rlsEstNoise φ θ_true hξ hpw hβ hlam hp hm hk hUnits i).const_mul _

/-- **Unbiasedness of segmented-profile RLS (Section `\label{reclr}`, line 350)**:
under zero-mean white noise and invertible information matrices on $[w, k]$, the expected RLS
parameter vector equals $\theta_*$: $\mathbb{E}[\theta_k] = \theta_*$. -/
theorem vecMean_rlsEstNoise_eq_true (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    vecMean μ (rlsEstNoise φ θ_true ξ w p m β lam k) = θ_true := by
  have heq :
      rlsEstNoise φ θ_true ξ w p m β lam k =
        fun ω ↦ θ_true +
          (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω := by
    ext ω i
    rw [rlsEstNoise_eq_add_inv_mulVec φ θ_true ξ hpw hβ hlam hp hm hk hUnits ω]
  have hint_mul : ∀ i : n,
      Integrable (fun ω ↦ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
        noiseWindowSum φ w p m β lam ξ (k : ℤ) ω) i) μ := fun i ↦
    (memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ)) i).integrable one_le_two
  have hint_eta : ∀ i : n,
      Integrable (fun ω ↦ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω i) μ := fun i ↦
    (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ) i).integrable one_le_two
  rw [heq, vecMean_add (fun i ↦ integrable_const (θ_true i)) hint_mul, vecMean_const,
    vecMean_mulVec _ hint_eta, vecMean_noiseWindowSum_eq_zero φ w p m β lam hξ (k : ℤ),
    Matrix.mulVec_zero, add_zero]

/-- **Unbiasedness of signal prediction**: $\mathbb{E}[\hat{y}_k] = \varphi_k^{\mathsf{T}}
\theta_*$ for every $k \ge w$. -/
theorem integral_rlsPredNoise_eq (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    ∫ ω, rlsPredNoise φ θ_true ξ w p m β lam k ω ∂μ = φ (k : ℤ) ⬝ᵥ θ_true := by
  simp only [rlsPredNoise_def, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_rlsEstNoise φ θ_true hξ hpw hβ hlam hp hm hk hUnits i).const_mul _).integrable
      one_le_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← vecMean_apply,
    vecMean_rlsEstNoise_eq_true φ θ_true hξ hpw hβ hlam hp hm hk hUnits]

/-- **Exponential decay of initial-condition bias (Section `\label{win}`, Item 5)**:
for an arbitrary deterministic initialization $\theta_w$, the mean error satisfies
$\mathbb{E}[\theta_k] - \theta_* = \lambda^{k-w} A_k^{-1} A_w (\theta_w - \theta_*)$. -/
theorem vecMean_rlsEstNoiseInit_sub_true (φ : ℤ → n → ℝ) (θ_true θw : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    vecMean μ (rlsEstNoiseInit φ θ_true θw ξ w p m β lam k) - θ_true =
      (lam ^ (k - w)) •
        ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
          (batchInfo φ w p m β lam (w : ℤ) *ᵥ (θw - θ_true))) := by
  ext i
  rw [Pi.sub_apply, vecMean_apply, Pi.smul_apply, smul_eq_mul]
  set b : ℝ := lam ^ (k - w) *
    ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
      (batchInfo φ w p m β lam (w : ℤ) *ᵥ (θw - θ_true))) i
  let f : Ω → ℝ := fun _ ↦ θ_true i + b
  let g : Ω → ℝ := fun ω ↦
    ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ noiseWindowSum φ w p m β lam ξ (k : ℤ) ω) i -
      lam ^ (k - w) * ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
        noiseWindowSum φ w p m β lam ξ (w : ℤ) ω) i
  have heq : (fun ω ↦ rlsEstNoiseInit φ θ_true θw ξ w p m β lam k ω i) = fun ω ↦ f ω + g ω := by
    ext ω
    have hsub := congrFun
      (rlsEstNoiseInit_sub_true φ θ_true θw ξ hpw hβ hlam hp hm hk hUnits ω) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub
    dsimp [f, g, b]
    exact eq_add_of_sub_eq hsub |>.trans (by ring)
  have hk_int : Integrable (fun ω ↦ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
      noiseWindowSum φ w p m β lam ξ (k : ℤ) ω) i) μ :=
    (memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ)) i).integrable one_le_two
  have hw_int : Integrable (fun ω ↦ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
      noiseWindowSum φ w p m β lam ξ (w : ℤ) ω) i) μ :=
    (memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ (w : ℤ)) i).integrable one_le_two
  have hg_int : Integrable g μ := hk_int.sub (hw_int.const_mul _)
  have hk0 : ∫ ω, ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
      noiseWindowSum φ w p m β lam ξ (k : ℤ) ω) i ∂μ = 0 := by
    rw [← vecMean_apply, vecMean_mulVec _ fun j ↦
      (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ) j).integrable one_le_two,
      vecMean_noiseWindowSum_eq_zero φ w p m β lam hξ (k : ℤ), Matrix.mulVec_zero, Pi.zero_apply]
  have hw0 : ∫ ω, ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
      noiseWindowSum φ w p m β lam ξ (w : ℤ) ω) i ∂μ = 0 := by
    rw [← vecMean_apply, vecMean_mulVec _ fun j ↦
      (memLp_noiseWindowSum φ w p m β lam hξ (w : ℤ) j).integrable one_le_two,
      vecMean_noiseWindowSum_eq_zero φ w p m β lam hξ (w : ℤ), Matrix.mulVec_zero, Pi.zero_apply]
  have hg0 : ∫ ω, g ω ∂μ = 0 := by
    dsimp only [g]
    rw [integral_sub hk_int (hw_int.const_mul _), integral_const_mul, hk0, hw0, mul_zero, sub_zero]
  rw [heq, integral_add (integrable_const _) hg_int, hg0, add_zero,
    integral_const, probReal_univ, one_smul]
  dsimp only [b]
  ring

/-- **Exact estimation covariance matrix**:
$\mathrm{Cov}(\theta_k) = \sigma^2 A_k^{-1} W_k A_k^{-1}$. -/
theorem vecCov_rlsEstNoise_eq (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) =
      σSq • ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *
        weightedSqGram φ w p m β lam (k : ℤ) *
        (batchInfo φ w p m β lam (k : ℤ))⁻¹) := by
  have heq :
      rlsEstNoise φ θ_true ξ w p m β lam k =
        fun ω ↦ (batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ
          noiseWindowSum φ w p m β lam ξ (k : ℤ) ω + θ_true := by
    ext ω i
    rw [rlsEstNoise_eq_add_inv_mulVec φ θ_true ξ hpw hβ hlam hp hm hk hUnits ω,
      Pi.add_apply, Pi.add_apply, add_comm]
  have hsym : ((batchInfo φ w p m β lam (k : ℤ))⁻¹)ᵀ = (batchInfo φ w p m β lam (k : ℤ))⁻¹ :=
    (batchInfo_isSymm φ w p m β lam (k : ℤ)).inv.eq
  rw [heq, vecCov_add_const (fun i ↦ (memLp_mulVec _ (memLp_noiseWindowSum φ w p m β lam hξ
    (k : ℤ)) i).integrable one_le_two), vecCov_mulVec _
    (memLp_noiseWindowSum φ w p m β lam hξ (k : ℤ)),
    vecCov_noiseWindowSum_eq φ w p m β lam hξ (k : ℤ), hsym, Matrix.mul_smul, Matrix.smul_mul]

/-- **Loewner covariance dominance**: when $0 \le \beta \le 1$ and $0 < \lambda \le 1$,
$\mathrm{Cov}(\theta_k) \preceq \sigma^2 A_k^{-1}$. -/
theorem vecCov_rlsEstNoise_le (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) ≤
      σSq • (batchInfo φ w p m β lam (k : ℤ))⁻¹ := by
  set Ak := batchInfo φ w p m β lam (k : ℤ)
  set Wk := weightedSqGram φ w p m β lam (k : ℤ)
  have hdet := (Matrix.isUnit_iff_isUnit_det Ak).mp (hUnits k hk le_rfl)
  have hsym : (Ak⁻¹)ᵀ = Ak⁻¹ := (batchInfo_isSymm φ w p m β lam (k : ℤ)).inv.eq
  have hWA : (Ak - Wk).PosSemidef :=
    Matrix.le_iff.mp (weightedSqGram_le_batchInfo φ w p m hβ0 hβ1 hlam0.le hlam1 (k : ℤ))
  have hconj := hWA.mul_mul_conjTranspose_same Ak⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym] at hconj
  have hdiff :
      Ak⁻¹ * Ak * Ak⁻¹ - Ak⁻¹ * Wk * Ak⁻¹ = Ak⁻¹ * (Ak - Wk) * Ak⁻¹ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hinv_id : Ak⁻¹ * Ak * Ak⁻¹ = Ak⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [← hdiff, hinv_id] at hconj
  rw [vecCov_rlsEstNoise_eq φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits, Matrix.le_iff,
    ← smul_sub]
  exact hconj.smul hξ.sigmaSq_nonneg

/-- **Loewner covariance lower bound**: if $c \le w_j$ across the window, then
$(c \sigma^2) A_k^{-1} \preceq \mathrm{Cov}(\theta_k)$. -/
theorem smul_inv_batchInfo_le_vecCov_rlsEstNoise (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam c : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hlam0 : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p)
    (hc_le : ∀ j : Fin w, c ≤ segWeight p m β lam j.val) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) :
    (c * σSq) • (batchInfo φ w p m β lam (k : ℤ))⁻¹ ≤
      vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) := by
  set Ak := batchInfo φ w p m β lam (k : ℤ)
  set Wk := weightedSqGram φ w p m β lam (k : ℤ)
  have hdet := (Matrix.isUnit_iff_isUnit_det Ak).mp (hUnits k hk le_rfl)
  have hsym : (Ak⁻¹)ᵀ = Ak⁻¹ := (batchInfo_isSymm φ w p m β lam (k : ℤ)).inv.eq
  have hcA : (Wk - c • Ak).PosSemidef :=
    Matrix.le_iff.mp (smul_batchInfo_le_weightedSqGram φ w p m hβ0 hlam0.le hc_le (k : ℤ))
  have hconj := hcA.mul_mul_conjTranspose_same Ak⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym] at hconj
  have hdiff :
      Ak⁻¹ * Wk * Ak⁻¹ - c • Ak⁻¹ = Ak⁻¹ * (Wk - c • Ak) * Ak⁻¹ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [← hdiff] at hconj
  rw [vecCov_rlsEstNoise_eq φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits, Matrix.le_iff,
    mul_comm c σSq, ← smul_smul, ← smul_sub]
  exact hconj.smul hξ.sigmaSq_nonneg

omit [DecidableEq n] in
private lemma variance_dotProduct_eq_vecCov {X : Ω → n → ℝ}
    (hX : ∀ i : n, MemLp (fun ω ↦ X ω i) 2 μ) (u : n → ℝ) :
    Var[fun ω ↦ u ⬝ᵥ X ω; μ] = u ⬝ᵥ (vecCov μ X *ᵥ u) := by
  have heq : (fun ω ↦ u ⬝ᵥ X ω) = fun ω ↦ ∑ i : n, u i * X ω i := by
    ext ω
    simp [dotProduct]
  rw [heq, variance_fun_sum fun i ↦ (hX i).const_mul (u i)]
  simp only [dotProduct, Matrix.mulVec, vecCov_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- **Exact directional variance quadratic form**:
$\mathrm{Var}[u^{\mathsf{T}} \theta_k] = u^{\mathsf{T}} \mathrm{Cov}(\theta_k) u$. -/
theorem variance_dotProduct_rlsEstNoise_eq (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ))) (u : n → ℝ) :
    Var[fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] =
      u ⬝ᵥ (vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) *ᵥ u) :=
  variance_dotProduct_eq_vecCov
    (memLp_rlsEstNoise φ θ_true hξ hpw hβ hlam hp hm hk hUnits) u

/-- **Directional eigenvalue-inverse variance bound (Section `\label{reclr}`, line 351)**:
for any direction $u \in \mathbb{R}^n$,
$\mathrm{Var}[u^{\mathsf{T}} (\theta_k - \theta_*)] = \mathrm{Var}[u^{\mathsf{T}} \theta_k]
\le \sigma^2 (u^{\mathsf{T}} A_k^{-1} u) \le \sigma^2 \lambda_{\min}(A_k)^{-1} \|u\|_2^2$. -/
theorem variance_dotProduct_rlsEstNoise_le [Nonempty n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef) (u : n → ℝ) :
    Var[fun ω ↦ u ⬝ᵥ (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true); μ] =
        Var[fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] ∧
      Var[fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] ≤
        σSq * (u ⬝ᵥ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ u)) ∧
      σSq * (u ⬝ᵥ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ u)) ≤
        σSq * hAk.isHermitian.minEigenvalue⁻¹ * (u ⬝ᵥ u) := by
  have hmem : MemLp (fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω) 2 μ := by
    simp only [dotProduct]
    exact memLp_finsetSum Finset.univ fun i _ ↦
      (memLp_rlsEstNoise φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits i).const_mul _
  have hshift :
      Var[fun ω ↦ u ⬝ᵥ (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true); μ] =
        Var[fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] := by
    simp_rw [dotProduct_sub]
    exact variance_sub_const hmem.aestronglyMeasurable _
  have hle_mat :
      vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) ≤
        σSq • (batchInfo φ w p m β lam (k : ℤ))⁻¹ :=
    vecCov_rlsEstNoise_le φ θ_true hξ hpw hβ0 hβ1 hlam0 hlam1 hp hm hk hUnits
  have hquad :
      0 ≤ u ⬝ᵥ ((σSq • (batchInfo φ w p m β lam (k : ℤ))⁻¹ -
        vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k)) *ᵥ u) := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hle_mat).dotProduct_mulVec_nonneg u
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at hquad
  have hvar_eq := variance_dotProduct_rlsEstNoise_eq φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits u
  have hupper := (hAk.inv_dotProduct_bounds u).2
  refine ⟨hshift, hvar_eq ▸ hquad, ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hupper hξ.sigmaSq_nonneg

/-- **Eigenvector variance proportionality (Section `\label{reclr}`, line 351)**: along any
orthonormal eigenbasis vector $v_i$ of $A_k$ with eigenvalue $\mu_i = \lambda_i(A_k) > 0$,
1. $\mathrm{Var}[v_i^{\mathsf{T}} \theta_k] \le \sigma^2 \mu_i^{-1}$, and
2. if $c \le w_j$ across the window, then
   $c \sigma^2 \mu_i^{-1} \le \mathrm{Var}[v_i^{\mathsf{T}} \theta_k]$. -/
theorem variance_dotProduct_eigenvector_rlsEstNoise_bounds [Nonempty n]
    (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ)
    {w p m : ℕ} {β lam : ℝ} (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p)
    {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef) (i : n) :
    let v : n → ℝ := (hAk.isHermitian.eigenvectorBasis i).ofLp
    let eig := hAk.isHermitian.eigenvalues i
    Var[fun ω ↦ v ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] ≤ σSq * eig⁻¹ ∧
      ∀ {c : ℝ}, (∀ j : Fin w, c ≤ segWeight p m β lam j.val) →
        c * σSq * eig⁻¹ ≤ Var[fun ω ↦ v ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] := by
  intro v eig
  let Ak := batchInfo φ w p m β lam (k : ℤ)
  have hdet := (Matrix.isUnit_iff_isUnit_det Ak).mp hAk.isUnit
  have hv_mul : Ak *ᵥ v = eig • v := hAk.isHermitian.mulVec_eigenvectorBasis i
  have heig_pos : 0 < eig := hAk.eigenvalues_pos i
  have hvinv : Ak⁻¹ *ᵥ v = eig⁻¹ • v := by
    have hid : Ak⁻¹ *ᵥ (Ak *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [hv_mul, Matrix.mulVec_smul] at hid
    calc Ak⁻¹ *ᵥ v = (eig⁻¹ * eig) • (Ak⁻¹ *ᵥ v) := by
          rw [inv_mul_cancel₀ heig_pos.ne', one_smul]
      _ = eig⁻¹ • (eig • (Ak⁻¹ *ᵥ v)) := by rw [smul_smul]
      _ = eig⁻¹ • v := by rw [hid]
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hnorm := hAk.isHermitian.eigenvectorBasis.norm_eq_one i
    have hnsq : ‖hAk.isHermitian.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, v, Real.norm_eq_abs, sq]
    rw [hnorm, one_pow] at hnsq
    exact hnsq.symm
  have hquad_inv : v ⬝ᵥ (Ak⁻¹ *ᵥ v) = eig⁻¹ := by
    rw [hvinv, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · have hup := (variance_dotProduct_rlsEstNoise_le φ θ_true hξ hpw hβ0 hβ1 hlam0 hlam1
      hp hm hk hUnits hAk v).2.1
    exact hquad_inv ▸ hup
  · intro c hc_le
    have hlo := smul_inv_batchInfo_le_vecCov_rlsEstNoise φ θ_true hξ hpw hβ0 hlam0
      hp hm hc_le hk hUnits
    have hquad : 0 ≤ v ⬝ᵥ ((vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) -
        (c * σSq) • Ak⁻¹) *ᵥ v) := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hquad_inv, ← variance_dotProduct_rlsEstNoise_eq φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits v,
      sub_nonneg] at hquad
    exact hquad

/-- **Mean-square parameter error trace bound**:
$\mathbb{E}[\|\theta_k - \theta_*\|_2^2] = \mathrm{tr}(\mathrm{Cov}(\theta_k))
\le \sigma^2 \mathrm{tr}(A_k^{-1}) \le n \sigma^2 \lambda_{\min}(A_k)^{-1}$. -/
theorem integral_normSq_rlsEstNoise_sub_true_le [Nonempty n] (φ : ℤ → n → ℝ) (θ_true : n → ℝ)
    {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p) {k : ℕ} (hk : w ≤ k)
    (hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)))
    (hAk : (batchInfo φ w p m β lam (k : ℤ)).PosDef) :
    ∫ ω, (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ⬝ᵥ
          (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ∂μ =
        (vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k)).trace ∧
      (vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k)).trace ≤
        σSq * ((batchInfo φ w p m β lam (k : ℤ))⁻¹).trace ∧
      σSq * ((batchInfo φ w p m β lam (k : ℤ))⁻¹).trace ≤
        (Fintype.card n : ℝ) * σSq * hAk.isHermitian.minEigenvalue⁻¹ := by
  have hmem := memLp_rlsEstNoise φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits
  have hmem_err : ∀ i : n, MemLp (fun ω ↦ (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) i)
      2 μ := fun i ↦ (hmem i).sub (memLp_const _)
  have hmean_err :
      vecMean μ (fun ω ↦ rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) = 0 := by
    rw [vecMean_sub (fun i ↦ (hmem i).integrable one_le_two) (fun i ↦ integrable_const (θ_true i)),
      vecMean_const, vecMean_rlsEstNoise_eq_true φ θ_true hξ hpw hβ0 hlam0 hp hm hk hUnits,
      sub_self]
  have hcov_err :
      vecCov μ (fun ω ↦ rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) =
        vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) :=
    vecCov_sub_const (fun i ↦ (hmem i).integrable one_le_two) θ_true
  have hms := integral_dotProduct_self_eq_vecMean_add_trace_vecCov (P := μ) hmem_err
  rw [hmean_err, dotProduct_zero, zero_add, hcov_err] at hms
  have hle_mat := vecCov_rlsEstNoise_le φ θ_true hξ hpw hβ0 hβ1 hlam0 hlam1 hp hm hk hUnits
  have htr_sub := (Matrix.le_iff.mp hle_mat).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at htr_sub
  have hdiag_le : ∀ i : n, (batchInfo φ w p m β lam (k : ℤ))⁻¹ i i ≤
      hAk.isHermitian.minEigenvalue⁻¹ := fun i ↦ by
    have hbd := (hAk.inv_dotProduct_bounds (Pi.single i 1)).2
    have hdot : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
      simp [dotProduct, Pi.single_apply]
    have hmul :
        (Pi.single i (1 : ℝ)) ⬝ᵥ ((batchInfo φ w p m β lam (k : ℤ))⁻¹ *ᵥ Pi.single i 1) =
          (batchInfo φ w p m β lam (k : ℤ))⁻¹ i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hdot, mul_one, hmul] at hbd
    exact hbd
  have htr_le : ((batchInfo φ w p m β lam (k : ℤ))⁻¹).trace ≤
      (Fintype.card n : ℝ) * hAk.isHermitian.minEigenvalue⁻¹ := by
    rw [Matrix.trace]
    calc ∑ i : n, (batchInfo φ w p m β lam (k : ℤ))⁻¹ i i
        ≤ ∑ _i : n, hAk.isHermitian.minEigenvalue⁻¹ := Finset.sum_le_sum fun i _ ↦ hdiag_le i
      _ = (Fintype.card n : ℝ) * hAk.isHermitian.minEigenvalue⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hms, htr_sub, ?_⟩
  calc σSq * ((batchInfo φ w p m β lam (k : ℤ))⁻¹).trace
      ≤ σSq * ((Fintype.card n : ℝ) * hAk.isHermitian.minEigenvalue⁻¹) :=
          mul_le_mul_of_nonneg_left htr_le hξ.sigmaSq_nonneg
    _ = (Fintype.card n : ℝ) * σSq * hAk.isHermitian.minEigenvalue⁻¹ := by ring

end WhiteNoiseMoments

/-! ### Forgetting-Factor Loewner Comparison and Spectral Conditioning -/

section LoewnerComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eigenvectorBasis_dotProduct_self {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (i : n) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have hn := hA.eigenvectorBasis.norm_eq_one i
  have hnsq : ‖hA.eigenvectorBasis i‖ ^ 2 =
      (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hn, one_pow] at hnsq
  exact hnsq.symm

/-- **Forgetting-factor Loewner and eigenvalue monotonicity** (Sections
`\label{fp}`–`\label{reclr}`): increasing forgetting parameters $\beta_1 \le \beta_2$ and
$\lambda_1 \le \lambda_2$ increases the information matrix
$A_k(\beta_1, \lambda_1) \preceq A_k(\beta_2, \lambda_2)$, preserves positive definiteness,
lowers the inverse information upper bound
$A_k(\beta_2, \lambda_2)^{-1} \preceq A_k(\beta_1, \lambda_1)^{-1}$, and decreases
$\lambda_{\min}(A_k)^{-1}$. -/
theorem batchInfo_inv_le_of_param_le (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β₁ β₂ lam₁ lam₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hlam₁ : 0 ≤ lam₁)
    (hβ : β₁ ≤ β₂) (hlam : lam₁ ≤ lam₂) (k : ℤ)
    (hA₁ : (batchInfo φ w p m β₁ lam₁ k).PosDef) :
    let A₁ := batchInfo φ w p m β₁ lam₁ k
    let A₂ := batchInfo φ w p m β₂ lam₂ k
    A₁ ≤ A₂ ∧
      ∃ hA₂ : A₂.PosDef,
        A₂⁻¹ ≤ A₁⁻¹ ∧
        (∀ [Nonempty n], hA₂.isHermitian.minEigenvalue⁻¹ ≤ hA₁.isHermitian.minEigenvalue⁻¹) := by
  intro A₁ A₂
  have hle : A₁ ≤ A₂ := by
    rw [Matrix.le_iff]
    exact batchInfo_sub_batchInfo_posSemidef_of_param_le φ w p m hβ hlam hβ₁ hlam₁ k
  have hA₂ : A₂.PosDef :=
    (add_sub_cancel A₁ A₂) ▸ hA₁.add_posSemidef (Matrix.le_iff.mp hle)
  have hinv_le : A₂⁻¹ ≤ A₁⁻¹ := hA₁.inv_le_inv hle
  refine ⟨hle, hA₂, hinv_le, ?_⟩
  intro _
  obtain ⟨i, hi⟩ := hA₂.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  let v : n → ℝ := (hA₂.isHermitian.eigenvectorBasis i).ofLp
  have hnorm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hA₂.isHermitian i
  have hAv2 : v ⬝ᵥ (A₂ *ᵥ v) = hA₂.isHermitian.minEigenvalue := by
    have hmul : A₂ *ᵥ v = hA₂.isHermitian.eigenvalues i • v :=
      hA₂.isHermitian.mulVec_eigenvectorBasis i
    rw [← hi, hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hAv1 : hA₁.isHermitian.minEigenvalue ≤ v ⬝ᵥ (A₁ *ᵥ v) := by
    simpa only [hnorm, mul_one] using hA₁.isHermitian.minEigenvalue_mul_dotProduct_le v
  have hv_le : v ⬝ᵥ (A₁ *ᵥ v) ≤ v ⬝ᵥ (A₂ *ᵥ v) := by
    have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hq
  have hmin_le : hA₁.isHermitian.minEigenvalue ≤ hA₂.isHermitian.minEigenvalue :=
    hAv1.trans (hv_le.trans_eq hAv2)
  exact inv_anti₀ hA₁.minEigenvalue_pos hmin_le

/-- **Harmonic maximum eigenvalue bound** (Sections `\label{fp}`–`\label{reclr}`): for any
multi-harmonic regressor $\varphi_k$ with $h + 1$ frequencies and $0 \le \beta, \lambda$,
$\lambda_{\max}(A_k) \le (h + 2) \sum_{j=0}^{w-1} w_j$. -/
theorem maxEigenvalue_batchInfo_harmonic_le {h w p m : ℕ} (q : Fin (h + 1) → ℝ)
    {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ)
    (hAk : (batchInfo (harmonicRegressor q) w p m β lam k).PosDef) :
    hAk.isHermitian.maxEigenvalue ≤
      (h + 2 : ℝ) * ∑ j : Fin w, segWeight p m β lam j.val := by
  let Ak := batchInfo (harmonicRegressor q) w p m β lam k
  obtain ⟨i, hi⟩ := hAk.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : Fin (harmonicDim h) → ℝ := (hAk.isHermitian.eigenvectorBasis i).ofLp
  have hnorm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hAk.isHermitian i
  have hAv : v ⬝ᵥ (Ak *ᵥ v) = hAk.isHermitian.maxEigenvalue := by
    have hmul : Ak *ᵥ v = hAk.isHermitian.eigenvalues i • v :=
      hAk.isHermitian.mulVec_eigenvectorBasis i
    rw [← hi, hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  rw [← hAv, dotProduct_batchInfo_mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (harmonicRegressor q (k - (j.val : ℤ))) v
  have hφ_sq :
      (∑ l : Fin (harmonicDim h), (harmonicRegressor q (k - (j.val : ℤ)) l) ^ 2) =
        (h + 2 : ℝ) := by
    have hself := harmonicRegressor_dotProduct_self q (k - (j.val : ℤ))
    simpa only [dotProduct, sq] using hself
  have hv_sq : (∑ l : Fin (harmonicDim h), v l ^ 2) = 1 := by
    simpa only [dotProduct, sq] using hnorm
  rw [hφ_sq, hv_sq, mul_one] at hcs
  have hdot_sq : (harmonicRegressor q (k - (j.val : ℤ)) ⬝ᵥ v) ^ 2 ≤ (h + 2 : ℝ) := by
    simpa only [dotProduct] using hcs
  calc segWeight p m β lam j.val * (harmonicRegressor q (k - (j.val : ℤ)) ⬝ᵥ v) ^ 2
      ≤ segWeight p m β lam j.val * (h + 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hdot_sq (segWeight_nonneg hβ hlam j.val)
    _ = (h + 2 : ℝ) * segWeight p m β lam j.val := mul_comm _ _

/-- **Euclidean condition number of `batchInfo`**: for any positive-definite sliding-window
information matrix $A_k$, $\|A_k\| \|A_k^{-1}\| = \lambda_{\max}(A_k) / \lambda_{\min}(A_k)$. -/
theorem condNumber_batchInfo_eq [Nonempty n] (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (hAk : (batchInfo φ w p m β lam k).PosDef) :
    ‖batchInfo φ w p m β lam k‖ * ‖(batchInfo φ w p m β lam k)⁻¹‖ =
      hAk.isHermitian.maxEigenvalue / hAk.isHermitian.minEigenvalue :=
  hAk.l2_opNorm_mul_l2_opNorm_inv

/-- **Uniform-weight condition-number bound (Sections `\label{fp}`–`\label{reclr}`)**: if
$0 < c \le w_j$ across the window with $0 \le \beta \le 1$ and $0 \le \lambda \le 1$, then
$\lambda_{\min}(A_k) \ge c \lambda_{\min}(A_{k,0})$ and
$\kappa_2(A_k) \le \kappa_2(A_{k,0}) / c$, where
$A_{k,0} = \sum_{j<w} \varphi_{k-j} \varphi_{k-j}^{\mathsf{T}}$. -/
theorem condNumber_batchInfo_le_of_weight_ge [Nonempty n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β lam c : ℝ} (hc : 0 < c) (hc_le : ∀ j : Fin w, c ≤ segWeight p m β lam j.val)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (k : ℤ)
    (hAk : (batchInfo φ w p m β lam k).PosDef)
    (hA0 : (expWindowInfo φ w 1 k).PosDef) :
    c * hA0.isHermitian.minEigenvalue ≤ hAk.isHermitian.minEigenvalue ∧
      ‖batchInfo φ w p m β lam k‖ * ‖(batchInfo φ w p m β lam k)⁻¹‖ ≤
        (‖expWindowInfo φ w 1 k‖ * ‖(expWindowInfo φ w 1 k)⁻¹‖) / c := by
  let Ak := batchInfo φ w p m β lam k
  let A0 := expWindowInfo φ w 1 k
  have hA0_eq : A0 = ∑ j : Fin w, Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp [A0, expWindowInfo_def]
  have hle_A0 : Ak ≤ A0 := by
    rw [Matrix.le_iff, hA0_eq]
    exact sum_vecMulVec_sub_batchInfo_posSemidef φ w p m hβ0 hβ1 hlam0 hlam1 k
  have hcA0_le : c • A0 ≤ Ak := by
    rw [Matrix.le_iff]
    have hdiff : Ak - c • A0 =
        ∑ j : Fin w, (segWeight p m β lam j.val - c) •
          Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
      simp only [Ak, batchInfo_def, hA0_eq, Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul]
    rw [hdiff]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun j _ ↦
        (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul
          (sub_nonneg.mpr (hc_le j))
  have hmin_ge : c * hA0.isHermitian.minEigenvalue ≤ hAk.isHermitian.minEigenvalue := by
    obtain ⟨i, hi⟩ := hAk.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let v : n → ℝ := (hAk.isHermitian.eigenvectorBasis i).ofLp
    have hnorm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hAk.isHermitian i
    have hAv : v ⬝ᵥ (Ak *ᵥ v) = hAk.isHermitian.minEigenvalue := by
      have hmul : Ak *ᵥ v = hAk.isHermitian.eigenvalues i • v :=
        hAk.isHermitian.mulVec_eigenvectorBasis i
      rw [← hi, hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
    have hA0v : hA0.isHermitian.minEigenvalue ≤ v ⬝ᵥ (A0 *ᵥ v) := by
      simpa only [hnorm, mul_one] using hA0.isHermitian.minEigenvalue_mul_dotProduct_le v
    have hquad : c * (v ⬝ᵥ (A0 *ᵥ v)) ≤ v ⬝ᵥ (Ak *ᵥ v) := by
      have hq := (Matrix.le_iff.mp hcA0_le).dotProduct_mulVec_nonneg v
      simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] using hq
    exact (mul_le_mul_of_nonneg_left hA0v hc.le).trans (hquad.trans_eq hAv)
  have hmax_le : hAk.isHermitian.maxEigenvalue ≤ hA0.isHermitian.maxEigenvalue := by
    obtain ⟨i, hi⟩ := hAk.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : n → ℝ := (hAk.isHermitian.eigenvectorBasis i).ofLp
    have hnorm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hAk.isHermitian i
    have hAv : v ⬝ᵥ (Ak *ᵥ v) = hAk.isHermitian.maxEigenvalue := by
      have hmul : Ak *ᵥ v = hAk.isHermitian.eigenvalues i • v :=
        hAk.isHermitian.mulVec_eigenvectorBasis i
      rw [← hi, hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
    have hA0v : v ⬝ᵥ (A0 *ᵥ v) ≤ hA0.isHermitian.maxEigenvalue := by
      simpa only [hnorm, mul_one] using hA0.isHermitian.dotProduct_le_maxEigenvalue_mul v
    have hquad : v ⬝ᵥ (Ak *ᵥ v) ≤ v ⬝ᵥ (A0 *ᵥ v) := by
      have hq := (Matrix.le_iff.mp hle_A0).dotProduct_mulVec_nonneg v
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hq
    exact hAv.symm.trans_le (hquad.trans hA0v)
  refine ⟨hmin_ge, ?_⟩
  rw [condNumber_batchInfo_eq φ w p m β lam k hAk, hA0.l2_opNorm_mul_l2_opNorm_inv, div_div]
  have hmax0_nonneg : 0 ≤ hA0.isHermitian.maxEigenvalue := by
    linarith [hA0.minEigenvalue_pos, hA0.isHermitian.minEigenvalue_le_maxEigenvalue]
  calc hAk.isHermitian.maxEigenvalue / hAk.isHermitian.minEigenvalue
      ≤ hA0.isHermitian.maxEigenvalue / hAk.isHermitian.minEigenvalue :=
        div_le_div_of_nonneg_right hmax_le hAk.minEigenvalue_pos.le
    _ ≤ hA0.isHermitian.maxEigenvalue / (hA0.isHermitian.minEigenvalue * c) :=
        div_le_div_of_nonneg_left hmax0_nonneg (mul_pos hA0.minEigenvalue_pos hc)
          (by linarith)

/-- **Directional variance monotonicity in forgetting factors (Sections
`\label{fp}`–`\label{reclr}`)**: increasing $0 < \beta_1 \le \beta_2 \le 1$ and
$0 < \lambda_1 \le \lambda_2 \le 1$ tightens the inverse-information Loewner bound
$A_k(\beta_2, \lambda_2)^{-1} \preceq A_k(\beta_1, \lambda_1)^{-1}$ and lowers the
eigenvalue-inverse directional variance bound $\sigma^2 \lambda_{\min}(A_k)^{-1}$. -/
theorem variance_dotProduct_rlsEstNoise_le_of_param_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Nonempty n]
    (φ : ℤ → n → ℝ) (θ_true : n → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ} (hξ : IsWhiteNoise ξ σSq μ)
    {w p m : ℕ} {β₁ β₂ lam₁ lam₂ : ℝ} (hpw : p + 2 ≤ w)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ ≤ 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hlam₂ : lam₂ ≤ 1)
    (hp₂ : p = 0 ∨ β₂ ≠ lam₂) (hm₂ : lam₂ ^ m ≠ β₂ ^ p)
    {k : ℕ} (hk : w ≤ k)
    (hUnits₂ : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β₂ lam₂ (s : ℤ)))
    (hA₁ : (batchInfo φ w p m β₁ lam₁ (k : ℤ)).PosDef) (u : n → ℝ) :
    let A₁ := batchInfo φ w p m β₁ lam₁ (k : ℤ)
    let A₂ := batchInfo φ w p m β₂ lam₂ (k : ℤ)
    ∃ hA₂ : A₂.PosDef,
      A₂⁻¹ ≤ A₁⁻¹ ∧
      Var[fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β₂ lam₂ k ω; μ] ≤
        σSq * (u ⬝ᵥ (A₂⁻¹ *ᵥ u)) ∧
      σSq * (u ⬝ᵥ (A₂⁻¹ *ᵥ u)) ≤ σSq * (u ⬝ᵥ (A₁⁻¹ *ᵥ u)) ∧
      σSq * hA₂.isHermitian.minEigenvalue⁻¹ ≤ σSq * hA₁.isHermitian.minEigenvalue⁻¹ := by
  intro A₁ A₂
  obtain ⟨_, hA₂, hinv_le, hmin_inv⟩ :=
    batchInfo_inv_le_of_param_le φ w p m hβ₁.le hlam₁.le hβ hlam (k : ℤ) hA₁
  have hβ₂_pos : 0 < β₂ := hβ₁.trans_le hβ
  have hlam₂_pos : 0 < lam₂ := hlam₁.trans_le hlam
  obtain ⟨_, hvar_le, _⟩ := variance_dotProduct_rlsEstNoise_le φ θ_true hξ
    hpw hβ₂_pos.le hβ₂ hlam₂_pos hlam₂ hp₂ hm₂ hk hUnits₂ hA₂ u
  have hquad_le : u ⬝ᵥ (A₂⁻¹ *ᵥ u) ≤ u ⬝ᵥ (A₁⁻¹ *ᵥ u) := by
    have hq := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg u
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hq
  refine ⟨hA₂, hinv_le, hvar_le, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hquad_le hξ.sigmaSq_nonneg
  · exact mul_le_mul_of_nonneg_left hmin_inv hξ.sigmaSq_nonneg

end LoewnerComparison

/-! ### Multi-Harmonic Global Statistical Spec and Conditioning Witness -/

section HarmonicAndWitnesses

/-- **Global multi-harmonic stochastic RLS theorem**: combining harmonic persistence of excitation
with white noise of variance $\sigma^2$, for distinct frequencies $q_0, \dots, q_h \in (0, \pi)$,
$w \ge \max(p + 2, 2h + 3)$, $0 < \beta \le 1$, $0 < \lambda \le 1$, $(p = 0 \lor \beta \ne
\lambda)$, and $\lambda^m \ne \beta^p$, for every $k \ge w$:
1. $A_k$ is symmetric positive definite,
2. $\mathbb{E}[\theta_k] = \theta_*$ and $\mathbb{E}[\hat{y}_k] = \varphi_k^{\mathsf{T}} \theta_*$,
3. $\mathrm{Cov}(\theta_k) \preceq \sigma^2 A_k^{-1}$,
4. $\mathrm{Var}[u^{\mathsf{T}} \theta_k] \le \sigma^2 \lambda_{\min}(A_k)^{-1} \|u\|_2^2$,
5. $\mathbb{E}[\|\theta_k - \theta_*\|_2^2] \le (2h + 3) \sigma^2 \lambda_{\min}(A_k)^{-1}$, and
6. the Chebyshev prediction tail probability satisfies the explicit eigenvalue-inverse bound. -/
theorem rls_harmonic_statistical_spec {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h w p m : ℕ} (hpw : p + 2 ≤ w) (hhw : harmonicDim h ≤ w)
    {q : Fin (h + 1) → ℝ} (hq_inj : Function.Injective q)
    (hq_mem : ∀ r, q r ∈ Set.Ioo (0 : ℝ) Real.pi)
    {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp : p = 0 ∨ β ≠ lam) (hm : lam ^ m ≠ β ^ p)
    (θ_true : Fin (harmonicDim h) → ℝ) {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    (hξ : IsWhiteNoise ξ σSq μ) (k : ℕ) (hk : w ≤ k) :
    let φ := harmonicRegressor q
    let Ak := batchInfo φ w p m β lam (k : ℤ)
    ∃ hAk : Ak.PosDef,
      vecMean μ (rlsEstNoise φ θ_true ξ w p m β lam k) = θ_true ∧
      ∫ ω, rlsPredNoise φ θ_true ξ w p m β lam k ω ∂μ = φ (k : ℤ) ⬝ᵥ θ_true ∧
      vecCov μ (rlsEstNoise φ θ_true ξ w p m β lam k) ≤ σSq • Ak⁻¹ ∧
      (∀ u : Fin (harmonicDim h) → ℝ,
        Var[fun ω ↦ u ⬝ᵥ rlsEstNoise φ θ_true ξ w p m β lam k ω; μ] ≤
          σSq * hAk.isHermitian.minEigenvalue⁻¹ * (u ⬝ᵥ u)) ∧
      ∫ ω, (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ⬝ᵥ
          (rlsEstNoise φ θ_true ξ w p m β lam k ω - θ_true) ∂μ ≤
        (harmonicDim h : ℝ) * σSq * hAk.isHermitian.minEigenvalue⁻¹ ∧
      (∀ {c : ℝ}, 0 < c →
        μ {ω | c ≤ |rlsPredNoise φ θ_true ξ w p m β lam k ω - φ (k : ℤ) ⬝ᵥ θ_true|} ≤
          ENNReal.ofReal
            (σSq * hAk.isHermitian.minEigenvalue⁻¹ * (φ (k : ℤ) ⬝ᵥ φ (k : ℤ)) / c ^ 2)) := by
  intro φ Ak
  have hAk : Ak.PosDef := batchInfo_harmonic_posDef hhw hq_inj hq_mem hβ0 hlam0 (k : ℤ)
  have hUnits : ∀ s : ℕ, w ≤ s → s ≤ k → IsUnit (batchInfo φ w p m β lam (s : ℤ)) :=
    fun s _ _ ↦ (batchInfo_harmonic_posDef hhw hq_inj hq_mem hβ0 hlam0 (s : ℤ)).isUnit
  refine ⟨hAk,
    vecMean_rlsEstNoise_eq_true φ θ_true hξ hpw hβ0.le hlam0 hp hm hk hUnits,
    integral_rlsPredNoise_eq φ θ_true hξ hpw hβ0.le hlam0 hp hm hk hUnits,
    vecCov_rlsEstNoise_le φ θ_true hξ hpw hβ0.le hβ1 hlam0 hlam1 hp hm hk hUnits,
    fun u ↦ by
      obtain ⟨_, h1, h2⟩ := variance_dotProduct_rlsEstNoise_le φ θ_true hξ
        hpw hβ0.le hβ1 hlam0 hlam1 hp hm hk hUnits hAk u
      exact h1.trans h2,
    ?_,
    ?_⟩
  · obtain ⟨hmse1, hmse2, hmse3⟩ := integral_normSq_rlsEstNoise_sub_true_le φ θ_true hξ
      hpw hβ0.le hβ1 hlam0 hlam1 hp hm hk hUnits hAk
    have htrans := hmse2.trans hmse3
    rw [Fintype.card_fin] at htrans
    exact hmse1 ▸ htrans
  · intro c hc
    have hmem := memLp_rlsPredNoise φ θ_true hξ hpw hβ0.le hlam0 hp hm hk hUnits
    have hmean := integral_rlsPredNoise_eq φ θ_true hξ hpw hβ0.le hlam0 hp hm hk hUnits
    have hcheb := meas_ge_le_variance_div_sq hmem hc
    rw [hmean] at hcheb
    obtain ⟨_, hv1, hv2⟩ := variance_dotProduct_rlsEstNoise_le φ θ_true hξ
      hpw hβ0.le hβ1 hlam0 hlam1 hp hm hk hUnits hAk (φ (k : ℤ))
    refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (hv1.trans hv2) (sq_nonneg c)

/-- **Rapid vs. segmented forgetting conditioning witness (Sections `\label{fp}`–`\label{reclr}`)**:
on `Fin 3` (`h = 0`, `q = ![π/2]`, `w = 4`, `p = 1`, `m = 1`, `β = 1/5`, `λ = 2/5`, `k = 0`), the
segmented information matrix $A_{\mathrm{seg}}$ dominates the rapid single-rate matrix
$A_{\mathrm{rapid}}$ in Loewner order, strictly lowers $\lambda_{\min}^{-1}$, and strictly
reduces the Euclidean condition number ($\kappa_2(A_{\mathrm{seg}}) \le 356 / 25 = 14.24 < 19.5
\le \kappa_2(A_{\mathrm{rapid}})$). -/
theorem rapid_vs_segmented_conditioning_witness :
    let q : Fin 1 → ℝ := ![Real.pi / 2]
    let φ := harmonicRegressor q
    let w : ℕ := 4
    let p : ℕ := 1
    let m : ℕ := 1
    let β : ℝ := 1 / 5
    let lam : ℝ := 2 / 5
    let A_rapid := expWindowInfo φ w β 0
    let A_seg := batchInfo φ w p m β lam 0
    A_rapid ≤ A_seg ∧
      ∃ (hRapid : A_rapid.PosDef) (hSeg : A_seg.PosDef),
        A_seg⁻¹ ≤ A_rapid⁻¹ ∧
        hSeg.isHermitian.minEigenvalue⁻¹ < hRapid.isHermitian.minEigenvalue⁻¹ ∧
        ‖A_seg‖ * ‖A_seg⁻¹‖ < ‖A_rapid‖ * ‖A_rapid⁻¹‖ := by
  intro q φ w p m β lam A_rapid A_seg
  have hβ0 : (0 : ℝ) < β := by dsimp [β]; norm_num
  have hlam0 : (0 : ℝ) < lam := by dsimp [lam]; norm_num
  have hq_inj : Function.Injective q := fun a b _ ↦ Subsingleton.elim a b
  have hq_mem : ∀ r : Fin 1, q r ∈ Set.Ioo (0 : ℝ) Real.pi := fun r ↦ by
    fin_cases r
    simp only [q, Set.mem_Ioo]
    exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hw0 : segWeight p m β lam 0 = 1 := segWeight_zero p m β lam
  have hw1 : segWeight p m β lam 1 = 1 / 5 := by
    rw [segWeight_of_le β lam (by decide : 1 ≤ p), pow_one]
  have hw2 : segWeight p m β lam 2 = 4 / 25 := by
    rw [segWeight_of_gt β lam (by decide : p < 2)]
    dsimp [m, p, lam]; norm_num
  have hw3 : segWeight p m β lam 3 = 8 / 125 := by
    rw [segWeight_of_gt β lam (by decide : p < 3)]
    dsimp [m, p, lam]; norm_num
  have hle : A_rapid ≤ A_seg := by
    rw [Matrix.le_iff]
    have hsub : A_seg - A_rapid =
        ∑ j : Fin 4, (segWeight p m β lam j.val - β ^ j.val) •
          Matrix.vecMulVec (φ (0 - (j.val : ℤ))) (φ (0 - (j.val : ℤ))) := by
      simp only [A_seg, A_rapid, batchInfo_def, expWindowInfo_def, w, ← Finset.sum_sub_distrib,
        sub_smul]
    rw [hsub]
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun j _ ↦ ?_
    have hnonneg : 0 ≤ segWeight p m β lam j.val - β ^ j.val := by
      fin_cases j
      · simp [hw0]
      · rw [pow_one, hw1]; dsimp [β]; norm_num
      · simp only [hw2]; dsimp [β]; norm_num
      · simp only [hw3]; dsimp [β]; norm_num
    exact (Matrix.posSemidef_vecMulVec_self_star (φ (0 - (j.val : ℤ)))).smul hnonneg
  have hRapid : A_rapid.PosDef := by
    have heq : batchInfo φ w 0 0 β β 0 = A_rapid :=
      batchInfo_zero_zero_eq_expWindowInfo φ w β β 0
    rw [← heq]
    exact batchInfo_harmonic_posDef (h := 0) (w := 4) (by decide) hq_inj hq_mem hβ0 hβ0 0
  have hSeg : A_seg.PosDef :=
    batchInfo_harmonic_posDef (h := 0) (w := 4) (by decide) hq_inj hq_mem hβ0 hlam0 0
  have hinv_le : A_seg⁻¹ ≤ A_rapid⁻¹ := hRapid.inv_le_inv hle
  have hφ_eq : ∀ (t : ℤ) (a b c : ℝ),
      harmonicRegressor q t (harmonicConstIdx 0) = a →
      harmonicRegressor q t (harmonicCosIdx 0) = b →
      harmonicRegressor q t (harmonicSinIdx 0) = c →
      φ t = ![a, b, c] := by
    intro t a b c ha hb hc
    have hc0 : (⟨0, by decide⟩ : Fin (harmonicDim 0)) = harmonicConstIdx 0 :=
      Fin.ext (harmonicConstIdx_val 0).symm
    have hc1 : (⟨1, by decide⟩ : Fin (harmonicDim 0)) = harmonicCosIdx 0 :=
      Fin.ext (harmonicCosIdx_val (0 : Fin 1)).symm
    have hc2 : (⟨2, by decide⟩ : Fin (harmonicDim 0)) = harmonicSinIdx 0 :=
      Fin.ext (harmonicSinIdx_val (0 : Fin 1)).symm
    ext i
    dsimp only [φ]
    fin_cases i
    · rw [hc0]; dsimp only; rw [ha, ← hc0]; simp
    · rw [hc1]; dsimp only; rw [hb, ← hc1]; simp
    · rw [hc2]; dsimp only; rw [hc, ← hc2]; simp
  have hφ0 : φ 0 = ![1, 1, 0] := by
    refine hφ_eq 0 1 1 0 (harmonicRegressor_constIdx q 0) ?_ ?_
    · rw [harmonicRegressor_cosIdx]; simp
    · rw [harmonicRegressor_sinIdx]; simp
  have hφ1 : φ (-1 : ℤ) = ![1, 0, -1] := by
    refine hφ_eq (-1) 1 0 (-1) (harmonicRegressor_constIdx q (-1)) ?_ ?_
    · rw [harmonicRegressor_cosIdx]
      have harg : q 0 * ((-1 : ℤ) : ℝ) = -(Real.pi / 2) := by dsimp [q]; push_cast; ring
      rw [harg, Real.cos_neg, Real.cos_pi_div_two]
    · rw [harmonicRegressor_sinIdx]
      have harg : q 0 * ((-1 : ℤ) : ℝ) = -(Real.pi / 2) := by dsimp [q]; push_cast; ring
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have hφ2 : φ (-2 : ℤ) = ![1, -1, 0] := by
    refine hφ_eq (-2) 1 (-1) 0 (harmonicRegressor_constIdx q (-2)) ?_ ?_
    · rw [harmonicRegressor_cosIdx]
      have harg : q 0 * ((-2 : ℤ) : ℝ) = -Real.pi := by dsimp [q]; push_cast; ring
      rw [harg, Real.cos_neg, Real.cos_pi]
    · rw [harmonicRegressor_sinIdx]
      have harg : q 0 * ((-2 : ℤ) : ℝ) = -Real.pi := by dsimp [q]; push_cast; ring
      rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
  have hφ3 : φ (-3 : ℤ) = ![1, 0, 1] := by
    refine hφ_eq (-3) 1 0 1 (harmonicRegressor_constIdx q (-3)) ?_ ?_
    · rw [harmonicRegressor_cosIdx]
      have harg : q 0 * ((-3 : ℤ) : ℝ) = -(Real.pi / 2 + Real.pi) := by
        dsimp [q]; push_cast; ring
      rw [harg, Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    · rw [harmonicRegressor_sinIdx]
      have harg : q 0 * ((-3 : ℤ) : ℝ) = -(Real.pi / 2 + Real.pi) := by
        dsimp [q]; push_cast; ring
      rw [harg, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
  have hdot3 : ∀ (a u : Fin 3 → ℝ), a ⬝ᵥ u = a 0 * u 0 + a 1 * u 1 + a 2 * u 2 := by
    intro a u
    simp only [dotProduct, Fin.sum_univ_three]
  have hrapid_quad : ∀ u : Fin 3 → ℝ,
      u ⬝ᵥ (A_rapid *ᵥ u) =
        (u 0 + u 1) ^ 2 + (1 / 5) * (u 0 - u 2) ^ 2 +
          (1 / 25) * (u 0 - u 1) ^ 2 + (1 / 125) * (u 0 + u 2) ^ 2 := by
    intro u
    have hsum :
        u ⬝ᵥ (A_rapid *ᵥ u) =
          ∑ j : Fin 4, β ^ j.val * (φ (0 - (j.val : ℤ)) ⬝ᵥ u) ^ 2 := by
      have heq : A_rapid = batchInfo φ w 0 0 β β 0 :=
        (batchInfo_zero_zero_eq_expWindowInfo φ w β β 0).symm
      rw [heq, dotProduct_batchInfo_mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j.val with hj | hj
      · simp [hj]
      · rw [segWeight_of_gt β β hj]
        simp
    rw [hsum, Fin.sum_univ_four]
    change β ^ 0 * (φ 0 ⬝ᵥ u) ^ 2 + β ^ 1 * (φ (-1) ⬝ᵥ u) ^ 2 +
        β ^ 2 * (φ (-2) ⬝ᵥ u) ^ 2 + β ^ 3 * (φ (-3) ⬝ᵥ u) ^ 2 = _
    rw [hφ0, hφ1, hφ2, hφ3, hdot3, hdot3, hdot3, hdot3]
    simp [β]
    ring
  have hrapid_min_le : hRapid.isHermitian.minEigenvalue ≤ 8 / 125 := by
    let v : Fin 3 → ℝ := ![-1, 1, -1]
    have hv_dot : v ⬝ᵥ v = 3 := by
      simp [v, dotProduct, Fin.sum_univ_three]; norm_num
    have hv_quad : v ⬝ᵥ (A_rapid *ᵥ v) = 24 / 125 := by
      rw [hrapid_quad]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hbd := hRapid.isHermitian.minEigenvalue_mul_dotProduct_le v
    rw [hv_dot, hv_quad] at hbd
    linarith
  have hrapid_max_ge : 156 / 125 ≤ hRapid.isHermitian.maxEigenvalue := by
    let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    have he_dot : e₀ ⬝ᵥ e₀ = 1 := by
      simp [e₀, dotProduct, Fin.sum_univ_three]
    have he_quad : e₀ ⬝ᵥ (A_rapid *ᵥ e₀) = 156 / 125 := by
      rw [hrapid_quad]
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hbd := hRapid.isHermitian.dotProduct_le_maxEigenvalue_mul e₀
    rw [he_dot, he_quad, mul_one] at hbd
    exact hbd
  have hrapid_inv_min_ge : 125 / 8 ≤ hRapid.isHermitian.minEigenvalue⁻¹ := by
    have hpos := hRapid.minEigenvalue_pos
    have h1 := inv_anti₀ hpos hrapid_min_le
    norm_num at h1
    exact h1
  have hrapid_cond_ge : 39 / 2 ≤ ‖A_rapid‖ * ‖A_rapid⁻¹‖ := by
    rw [hRapid.l2_opNorm_mul_l2_opNorm_inv, div_eq_mul_inv]
    calc (39 : ℝ) / 2 = (156 / 125) * (125 / 8) := by norm_num
      _ ≤ hRapid.isHermitian.maxEigenvalue * hRapid.isHermitian.minEigenvalue⁻¹ :=
          mul_le_mul hrapid_max_ge hrapid_inv_min_ge (by norm_num) (by linarith)
  have hseg_quad : ∀ u : Fin 3 → ℝ,
      u ⬝ᵥ (A_seg *ᵥ u) =
        (u 0 + u 1) ^ 2 + (1 / 5) * (u 0 - u 2) ^ 2 +
          (4 / 25) * (u 0 - u 1) ^ 2 + (8 / 125) * (u 0 + u 2) ^ 2 := by
    intro u
    rw [dotProduct_batchInfo_mulVec, Fin.sum_univ_four]
    change segWeight p m β lam 0 * (φ 0 ⬝ᵥ u) ^ 2 +
        segWeight p m β lam 1 * (φ (-1) ⬝ᵥ u) ^ 2 +
        segWeight p m β lam 2 * (φ (-2) ⬝ᵥ u) ^ 2 +
        segWeight p m β lam 3 * (φ (-3) ⬝ᵥ u) ^ 2 = _
    rw [hw0, hw1, hw2, hw3, hφ0, hφ1, hφ2, hφ3, hdot3, hdot3, hdot3, hdot3]
    simp
    ring
  have hseg_min_ge : 1 / 5 ≤ hSeg.isHermitian.minEigenvalue := by
    obtain ⟨i, hi⟩ := hSeg.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let u : Fin 3 → ℝ := (hSeg.isHermitian.eigenvectorBasis i).ofLp
    have hu_dot : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hSeg.isHermitian i
    have hAu : u ⬝ᵥ (A_seg *ᵥ u) = hSeg.isHermitian.minEigenvalue := by
      have hmul : A_seg *ᵥ u = hSeg.isHermitian.eigenvalues i • u :=
        hSeg.isHermitian.mulVec_eigenvectorBasis i
      rw [← hi, hmul, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
    have hu_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      simpa only [dotProduct, Fin.sum_univ_three, sq] using hu_dot
    have hquad_ge : 1 / 5 ≤ u ⬝ᵥ (A_seg *ᵥ u) := by
      rw [hseg_quad]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 + 7 / 8 * u 0), sq_nonneg (u 2 - 17 / 8 * u 0)]
    exact hquad_ge.trans_eq hAu
  have hseg_inv_min_le : hSeg.isHermitian.minEigenvalue⁻¹ ≤ 5 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 5) hseg_min_ge
    norm_num at h1
    exact h1
  have hseg_max_le : hSeg.isHermitian.maxEigenvalue ≤ 356 / 125 := by
    have hbd := maxEigenvalue_batchInfo_harmonic_le (h := 0) (w := 4) (p := 1) (m := 1)
      q hβ0.le hlam0.le 0 hSeg
    have hwsum : (∑ j : Fin 4, segWeight 1 1 β lam j.val) = 178 / 125 := by
      rw [Fin.sum_univ_four]
      change segWeight p m β lam 0 + segWeight p m β lam 1 +
        segWeight p m β lam 2 + segWeight p m β lam 3 = 178 / 125
      rw [hw0, hw1, hw2, hw3]
      norm_num
    rw [hwsum] at hbd
    norm_num at hbd
    exact hbd
  have hseg_cond_le : ‖A_seg‖ * ‖A_seg⁻¹‖ ≤ 356 / 25 := by
    rw [condNumber_batchInfo_eq φ w p m β lam 0 hSeg, div_eq_mul_inv]
    calc hSeg.isHermitian.maxEigenvalue * hSeg.isHermitian.minEigenvalue⁻¹
        ≤ (356 / 125) * 5 :=
            mul_le_mul hseg_max_le hseg_inv_min_le
              (inv_nonneg.mpr hSeg.minEigenvalue_pos.le) (by norm_num)
      _ = 356 / 25 := by norm_num
  refine ⟨hle, hRapid, hSeg, hinv_le, ?_, ?_⟩
  · linarith
  · linarith

end HarmonicAndWitnesses

end Papers.arxiv_2511_15273
