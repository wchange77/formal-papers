module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2506_12693.Defs
public import Papers.arxiv_2506_12693.GaussianDenoising

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Residual MSE Decompositions and Hyperparameter Selection

This module formalizes the residual mean-squared-error (MSE) decompositions and noise-scale
estimation rules used to calibrate the Lagrangian rate-distortion hyperparameter $\lambda$ under
both additive white Gaussian noise (AWGN) and Poisson observation models in Section 4
(`par:setting-lambda`, `main.tex` lines 440–462, and Table 1 `tab:poisson-estimation`, lines
463–486) of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Gaussian residual MSE decompositions** (`awgn_residual_mse_pointwise`,
   `awgn_residual_mse_expectation`, `awgn_residual_mse_expectation_of_bdd`,
   `awgn_residual_mse_expectation_of_codebook`): exact pointwise and expected decompositions
   \[
     \frac{1}{n}\mathbb{E}[\|y - \hat{x}\|_2^2] =
       \sigma_z^2 + \frac{1}{n}\mathbb{E}[\|x - \hat{x}\|_2^2] +
       \frac{2}{n}\mathbb{E}[\langle z, x - \hat{x}\rangle],
   \]
   together with automatic integrability specializations for bounded and finite-codebook denoisers.
2. **Empirical Poisson scale estimator $\hat{\alpha}$** (`poissonScaleEstimator`,
   `integral_poissonScaleEstimator`, `variance_poissonScaleEstimator`,
   `integral_sub_sq_poissonScaleEstimator`): unbiasedness $\mathbb{E}[\hat{\alpha}] = \alpha$ and
   $O(1/n)$ mean-squared concentration $\mathrm{Var}(\hat{\alpha}) =
   \mathbb{E}[(\hat{\alpha} - \alpha)^2] = \frac{2\alpha}{n}$ under $\frac{1}{n}\sum_{i=1}^n x_i =
   \frac{1}{2}$.
3. **Normalized Poisson residual MSE decompositions and $1/(2\alpha)$ leading floor**
   (`poisson_residual_mse_pointwise`, `poisson_residual_mse_expectation`,
   `poisson_residual_mse_expectation_of_bdd`, `poisson_residual_mse_expectation_of_codebook`,
   `poisson_residual_mse_leading_eq_one_div_two_alpha`).
4. **Counterexample to the omitted $1/\alpha$ cross-term prefactor in equation (11)**
   (`poisson_residual_mse_printed_cross_term_counterexample`).

## Main declarations

* `Papers.arxiv_2506_12693.awgn_residual_mse_pointwise`,
  `Papers.arxiv_2506_12693.awgn_residual_mse_expectation`,
  `Papers.arxiv_2506_12693.awgn_residual_mse_expectation_of_bdd`,
  `Papers.arxiv_2506_12693.awgn_residual_mse_expectation_of_codebook`: pointwise and expected
  AWGN residual MSE decompositions.
* `Papers.arxiv_2506_12693.poissonScaleEstimator`,
  `Papers.arxiv_2506_12693.integral_poissonScaleEstimator`,
  `Papers.arxiv_2506_12693.variance_poissonScaleEstimator`,
  `Papers.arxiv_2506_12693.integral_sub_sq_poissonScaleEstimator`: empirical Poisson scale
  estimator $\hat{\alpha} = \frac{2}{n}\sum_{i=1}^n y_i$, its unbiasedness, and its
  $\frac{2\alpha}{n}$ variance under independent Poisson observations.
* `Papers.arxiv_2506_12693.poisson_residual_mse_pointwise`,
  `Papers.arxiv_2506_12693.poisson_residual_mse_expectation`,
  `Papers.arxiv_2506_12693.poisson_residual_mse_expectation_of_bdd`,
  `Papers.arxiv_2506_12693.poisson_residual_mse_expectation_of_codebook`,
  `Papers.arxiv_2506_12693.poisson_residual_mse_leading_eq_one_div_two_alpha`: normalized Poisson
  residual MSE decompositions and leading $\frac{1}{2\alpha}$ threshold.
* `Papers.arxiv_2506_12693.poisson_residual_mse_printed_cross_term_counterexample`: concrete
  `Poisson(1)` counterexample showing that omitting $\frac{1}{\alpha}$ in the cross term of
  equation (11) fails on genuine Poisson observations.

## Source correspondence

* Section 4 (`par:setting-lambda`, Case I, `main.tex` line 446, equation (10)):
  `awgn_residual_mse_pointwise`, `awgn_residual_mse_expectation`,
  `awgn_residual_mse_expectation_of_bdd`, `awgn_residual_mse_expectation_of_codebook`.
* Section 4 (`par:setting-lambda`, Case II, `main.tex` line 456):
  `poissonScaleEstimator`, `integral_poissonScaleEstimator`, `variance_poissonScaleEstimator`,
  `integral_sub_sq_poissonScaleEstimator`.
* Section 4 (`par:setting-lambda`, Case II, `main.tex` lines 458–462, equation (11)
  `eq:poiss-mse-decompose`, and Table 1 `tab:poisson-estimation`, lines 463–486):
  `poisson_residual_mse_pointwise`, `poisson_residual_mse_expectation`,
  `poisson_residual_mse_expectation_of_bdd`, `poisson_residual_mse_expectation_of_codebook`,
  `poisson_residual_mse_leading_eq_one_div_two_alpha`,
  `poisson_residual_mse_printed_cross_term_counterexample`.

## Formalization Notes

* In Section 4, equation (10) (`main.tex` line 446) and equation (11) (`eq:poiss-mse-decompose`,
  `main.tex` line 459) of `arXiv:2506.12693v1`, the middle term $\frac{1}{n}\|x - \hat{x}\|_2^2$ on
  the right-hand side omits the outer expectation $\mathbb{E}[\cdot]$ even though $\hat{x}$ is a
  function of the random observation $y$.
* In Section 4, equation (11) (`eq:poiss-mse-decompose`, `main.tex` line 459) of
  `arXiv:2506.12693v1`, expanding $\frac{1}{n}\mathbb{E}[\|(y/\alpha - x) + (x - \hat{x})\|_2^2]$
  yields the cross term
  $\frac{2}{n}\mathbb{E}[(y/\alpha - x)^\top (x - \hat{x})] =
  \frac{2}{n\alpha}\mathbb{E}[(y - \alpha x)^\top (x - \hat{x})]$, whereas the printed display
  writes $\frac{2}{n}\mathbb{E}[(y - \alpha x)^\top (x - \hat{x})]$ without the factor
  $\frac{1}{\alpha}$. Both `poisson_residual_mse_pointwise` and `poisson_residual_mse_expectation`
  prove the repaired identity with prefactor $\frac{2}{n\alpha}$, and
  `poisson_residual_mse_printed_cross_term_counterexample` provides a concrete `Poisson(1)` witness
  ($n = 1$, $\alpha = 2$, $x_1 = 1/2 \in (1/4, 3/4) \subset (0, 1)$, $\hat{x}(y) = y / 2$) on which
  the normalized residual MSE equals $0$ while the printed right-hand side evaluates to
  $-1/2 \ne 0$.
* In the inline prose following equation (11) (`main.tex` line 461), the stopping condition update
  is written informally as $\|\hat{x}^{(k)} - y\|^2 > \frac{1}{2\alpha}$ without normalizing $y$ by
  $\alpha$ or dividing by $n$, whereas equation (11) (`eq:poiss-mse-decompose`) and Table 1
  (`tab:poisson-estimation`) compare the per-symbol normalized residual
  $\frac{1}{n}\|y/\alpha - \hat{x}^{(k)}\|_2^2$ against $\frac{1}{2\alpha}$.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Nat

noncomputable section

/-! ### 1. Bounded-error and codebook integrability helpers -/

private theorem integrable_err_and_inner_of_norm_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin n → Ω → ℝ) (hv : ∀ i : Fin n, Integrable (v i) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hxhat_meas : AEStronglyMeasurable xhat P)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ ω, ‖x - xhat ω‖ ≤ M) :
    Integrable (fun ω ↦ ‖x - xhat ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ ⟪WithLp.toLp 2 (fun i ↦ v i ω), x - xhat ω⟫_ℝ) P := by
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ x - xhat ω) P :=
    aestronglyMeasurable_const.sub hxhat_meas
  have herr_meas : AEStronglyMeasurable (fun ω ↦ ‖x - xhat ω‖ ^ 2) P :=
    (continuous_pow 2).comp_aestronglyMeasurable hsub_meas.norm
  have herr : Integrable (fun ω ↦ ‖x - xhat ω‖ ^ 2) P := by
    refine (integrable_const (M ^ 2)).mono' herr_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbdd ω) 2
  have hinner_eq :
      (fun ω ↦ ⟪WithLp.toLp 2 (fun i ↦ v i ω), x - xhat ω⟫_ℝ) =
        fun ω ↦ ∑ i : Fin n, (x i - xhat ω i) * v i ω := by
    ext ω
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hcross : Integrable (fun ω ↦ ⟪WithLp.toLp 2 (fun i ↦ v i ω), x - xhat ω⟫_ℝ) P := by
    rw [hinner_eq]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hcoord_meas : AEStronglyMeasurable (fun ω ↦ xhat ω i) P :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_aestronglyMeasurable hxhat_meas
    have hprod_meas : AEStronglyMeasurable (fun ω ↦ (x i - xhat ω i) * v i ω) P :=
      (aestronglyMeasurable_const.sub hcoord_meas).mul (hv i).aestronglyMeasurable
    refine (((hv i).norm).const_mul M).mono' hprod_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsq_coord : (x i - xhat ω i) ^ 2 ≤ M ^ 2 := by
      have h1 : (x i - xhat ω i) ^ 2 ≤ ∑ j : Fin n, (x j - xhat ω j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - xhat ω j)) (Finset.mem_univ i)
      have h2 : ∑ j : Fin n, (x j - xhat ω j) ^ 2 = ‖x - xhat ω‖ ^ 2 :=
        (norm_sub_sq_eq_sum n x (xhat ω)).symm
      have h3 : ‖x - xhat ω‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbdd ω) 2
      linarith
    have habs_le : |x i - xhat ω i| ≤ M := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM]
      exact Real.sqrt_le_sqrt hsq_coord
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right habs_le (norm_nonneg (v i ω))
  exact ⟨herr, hcross⟩

private theorem exists_norm_sub_le_of_mem_codebook
    {Ω : Type*} {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (C : LossyCompressionCode n Q) (x : EuclideanSpace ℝ (Fin n))
    {xhat : Ω → EuclideanSpace ℝ (Fin n)} (hxhat_mem : ∀ ω, xhat ω ∈ C.codebook) :
    ∃ M, ∀ ω, ‖x - xhat ω‖ ≤ M := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun idx : C.Index ↦ ‖x - C.decode idx‖), ?_⟩
  intro ω
  rcases (C.mem_codebook_iff).mp (hxhat_mem ω) with ⟨idx, hidx⟩
  rw [← hidx]
  exact Finset.le_sup' (fun j : C.Index ↦ ‖x - C.decode j‖) (Finset.mem_univ idx)

/-! ### 2. Gaussian residual MSE decompositions -/

/-- Pointwise AWGN residual MSE decomposition: for any clean signal $x \in \mathbb{R}^n$, noise
vector $z \in \mathbb{R}^n$, noisy observation $x + z$, and denoised estimate
$\hat{x} \in \mathbb{R}^n$,
$\frac{1}{n} \|(x + z) - \hat{x}\|_2^2 = \frac{1}{n} \|z\|_2^2 + \frac{1}{n} \|x - \hat{x}\|_2^2 +
\frac{2}{n} \langle z, x - \hat{x}\rangle$. -/
theorem awgn_residual_mse_pointwise (n : ℕ) (x z xhat : EuclideanSpace ℝ (Fin n)) :
    perSymbolMSE n (x + z) xhat =
      (1 / (n : ℝ)) * ‖z‖ ^ 2 + perSymbolMSE n x xhat + (2 / (n : ℝ)) * ⟪z, x - xhat⟫_ℝ := by
  simp only [perSymbolMSE_def]
  have hsub : x + z - xhat = z + (x - xhat) := by abel
  rw [hsub, norm_add_sq_real]
  ring

private theorem gaussian_zero_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {σ_z : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P) :
    Integrable Z P ∧ Integrable (fun ω ↦ (Z ω) ^ 2) P ∧ ∫ ω, (Z ω) ^ 2 ∂P = σ_z ^ 2 := by
  have hmean : ∫ ω, Z ω ∂P = 0 :=
    (hZ.integral_eq).trans (integral_id_gaussianReal (μ := 0) (v := ⟨σ_z ^ 2, sq_nonneg σ_z⟩))
  have hvar : Var[Z; P] = σ_z ^ 2 :=
    (hZ.variance_eq).trans (variance_id_gaussianReal (μ := 0) (v := ⟨σ_z ^ 2, sq_nonneg σ_z⟩))
  have hmem : MemLp Z 2 P :=
    hZ.memLp (memLp_id_gaussianReal (μ := 0) (v := ⟨σ_z ^ 2, sq_nonneg σ_z⟩) 2)
  refine ⟨hmem.integrable one_le_two, hmem.integrable_sq, ?_⟩
  rw [variance_eq_sub hmem, hmean] at hvar
  simpa [Pi.pow_apply] using hvar

/-- Expected AWGN residual MSE decomposition: under an additive Gaussian noise model
$y(\omega) = \mathrm{awgnObs}\, x\, z\, \omega = x + z(\omega)$ where each coordinate $z_i$ has law
$\mathcal{N}(0, \sigma_z^2)$ and $n > 0$,
$\frac{1}{n} \mathbb{E}[\|y - \hat{x}\|_2^2] = \sigma_z^2 +
\frac{1}{n} \mathbb{E}[\|x - \hat{x}\|_2^2] +
\frac{2}{n} \mathbb{E}[\langle z, x - \hat{x}\rangle]$. -/
theorem awgn_residual_mse_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (σ_z : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Ω → ℝ)
    (hz : ∀ i : Fin n, HasLaw (z i) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hint_err : Integrable (fun ω ↦ ‖x - xhat ω‖ ^ 2) P)
    (hint_cross : Integrable (fun ω ↦ ⟪WithLp.toLp 2 (fun i ↦ z i ω), x - xhat ω⟫_ℝ) P) :
    (1 / (n : ℝ)) * (∫ ω, ‖awgnObs x z ω - xhat ω‖ ^ 2 ∂P) =
      σ_z ^ 2 + (1 / (n : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
        (2 / (n : ℝ)) * ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ z i ω), x - xhat ω⟫_ℝ ∂P := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz_int : ∀ i : Fin n, Integrable (fun ω ↦ (z i ω) ^ 2) P :=
    fun i ↦ (gaussian_zero_moments (hz i)).2.1
  have hz_mean : ∀ i : Fin n, ∫ ω, (z i ω) ^ 2 ∂P = σ_z ^ 2 :=
    fun i ↦ (gaussian_zero_moments (hz i)).2.2
  have hint_z : Integrable (fun ω ↦ ‖WithLp.toLp 2 (fun i ↦ z i ω)‖ ^ 2) P := by
    have h_eq : (fun ω ↦ ‖WithLp.toLp 2 (fun i ↦ z i ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin n, (z i ω) ^ 2 := by
      ext ω
      exact norm_sq_eq_sum n (WithLp.toLp 2 fun i ↦ z i ω)
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hz_int i
  have hint_z_val :
      (∫ ω, ‖WithLp.toLp 2 (fun i ↦ z i ω)‖ ^ 2 ∂P) = (n : ℝ) * σ_z ^ 2 := by
    have h_eq : (fun ω ↦ ‖WithLp.toLp 2 (fun i ↦ z i ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin n, (z i ω) ^ 2 := by
      ext ω
      exact norm_sq_eq_sum n (WithLp.toLp 2 fun i ↦ z i ω)
    rw [h_eq, integral_finsetSum Finset.univ fun i _ ↦ hz_int i]
    simp [hz_mean]
  have hpoint :
      (fun ω ↦ ‖awgnObs x z ω - xhat ω‖ ^ 2) =
        fun ω ↦ (‖WithLp.toLp 2 (fun i ↦ z i ω)‖ ^ 2 + ‖x - xhat ω‖ ^ 2) +
          2 * ⟪WithLp.toLp 2 (fun i ↦ z i ω), x - xhat ω⟫_ℝ := by
    ext ω
    rw [awgnObs_def]
    have hsub : x + WithLp.toLp 2 (fun i ↦ z i ω) - xhat ω =
        WithLp.toLp 2 (fun i ↦ z i ω) + (x - xhat ω) := by abel
    rw [hsub, norm_add_sq_real]
    ring
  rw [hpoint, integral_add (hint_z.fun_add hint_err) (hint_cross.const_mul 2),
    integral_add hint_z hint_err, integral_const_mul, hint_z_val]
  field_simp [hn']

/-- Bounded-estimator specialization of `awgn_residual_mse_expectation`: when `xhat` is strongly
measurable and uniformly bounded in distance to $x$, both integrability hypotheses hold
automatically. -/
theorem awgn_residual_mse_expectation_of_bdd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (σ_z : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Ω → ℝ)
    (hz : ∀ i : Fin n, HasLaw (z i) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hxhat_meas : AEStronglyMeasurable xhat P)
    (hbdd : ∃ M, ∀ ω, ‖x - xhat ω‖ ≤ M) :
    (1 / (n : ℝ)) * (∫ ω, ‖awgnObs x z ω - xhat ω‖ ^ 2 ∂P) =
      σ_z ^ 2 + (1 / (n : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
        (2 / (n : ℝ)) * ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ z i ω), x - xhat ω⟫_ℝ ∂P := by
  rcases hbdd with ⟨M, hM⟩
  have hz_int1 : ∀ i : Fin n, Integrable (z i) P :=
    fun i ↦ (gaussian_zero_moments (hz i)).1
  have hint := integrable_err_and_inner_of_norm_sub_le x z hz_int1 xhat hxhat_meas
    (le_max_right M 0) (fun ω ↦ (hM ω).trans (le_max_left M 0))
  exact awgn_residual_mse_expectation hn σ_z x z hz xhat hint.1 hint.2

/-- Finite-codebook specialization of `awgn_residual_mse_expectation`: for any lossy compression
code $C$ and strongly measurable codebook-valued estimator
$\hat{x}(\omega) \in C.\mathrm{codebook}$, the expected AWGN residual MSE decomposition holds with
no extra integrability assumptions. -/
theorem awgn_residual_mse_expectation_of_codebook
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (σ_z : ℝ)
    (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Ω → ℝ)
    (hz : ∀ i : Fin n, HasLaw (z i) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hxhat_meas : AEStronglyMeasurable xhat P)
    (hxhat_mem : ∀ ω, xhat ω ∈ C.codebook) :
    (1 / (n : ℝ)) * (∫ ω, ‖awgnObs x z ω - xhat ω‖ ^ 2 ∂P) =
      σ_z ^ 2 + (1 / (n : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
        (2 / (n : ℝ)) * ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ z i ω), x - xhat ω⟫_ℝ ∂P :=
  awgn_residual_mse_expectation_of_bdd hn σ_z x z hz xhat hxhat_meas
    (exists_norm_sub_le_of_mem_codebook C x hxhat_mem)

/-! ### 3. Empirical Poisson scale estimator and its moments -/

/-- Empirical Poisson scale estimator $\hat{\alpha} = \frac{2}{n} \sum_{i=1}^n y_i$ calibrated to
signals with sample mean $\frac{1}{n} \sum_{i=1}^n x_i = \frac{1}{2}$. -/
def poissonScaleEstimator (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  (2 / (n : ℝ)) * ∑ i : Fin n, y i

/-- Definitional expansion of `poissonScaleEstimator`. -/
theorem poissonScaleEstimator_def (n : ℕ) (y : Fin n → ℝ) :
    poissonScaleEstimator n y = (2 / (n : ℝ)) * ∑ i : Fin n, y i :=
  rfl

private theorem poisson_natCast_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℕ} {r : ℝ≥0} (hY : HasLaw Y (poissonMeasure r) P) :
    MemLp (fun ω ↦ (Y ω : ℝ)) 2 P ∧
      Integrable (fun ω ↦ (Y ω : ℝ)) P ∧
      (∫ ω, (Y ω : ℝ) ∂P) = (r : ℝ) ∧
      Var[fun ω ↦ (Y ω : ℝ); P] = (r : ℝ) ∧
      Integrable (fun ω ↦ ((Y ω : ℝ) - (r : ℝ)) ^ 2) P ∧
      (∫ ω, ((Y ω : ℝ) - (r : ℝ)) ^ 2 ∂P) = (r : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r) (poissonMeasure r) :=
    hasLaw_map (by fun_prop)
  have hY_real : HasLaw (fun ω ↦ (Y ω : ℝ)) Po(ℝ, r) P :=
    hcast.fun_comp hY
  have hmem2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P :=
    hY_real.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)
  have hint1 : Integrable (fun ω ↦ (Y ω : ℝ)) P :=
    hmem2.integrable one_le_two
  have hmean : (∫ ω, (Y ω : ℝ) ∂P) = (r : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hY_real
  have hvar_val : Var[fun ω ↦ (Y ω : ℝ); P] = (r : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hY_real
  have hint_sub_sq : Integrable (fun ω ↦ ((Y ω : ℝ) - (r : ℝ)) ^ 2) P :=
    (hmem2.sub (memLp_const (r : ℝ))).integrable_sq
  have hcentered : (∫ ω, ((Y ω : ℝ) - (r : ℝ)) ^ 2 ∂P) = (r : ℝ) := by
    have hv := hvar_val
    rw [variance_eq_integral hY_real.aemeasurable, hmean] at hv
    exact hv
  exact ⟨hmem2, hint1, hmean, hvar_val, hint_sub_sq, hcentered⟩

/-- Unbiasedness of `poissonScaleEstimator`: if $Y_i \sim \mathrm{Poisson}(\alpha x_i)$ with
$\alpha \ge 0$, $x_i \ge 0$, and $\frac{1}{n} \sum_{i=1}^n x_i = \frac{1}{2}$, then
$\mathbb{E}[\hat{\alpha}] = \mathbb{E}\left[\frac{2}{n} \sum_{i=1}^n Y_i\right] = \alpha$. -/
theorem integral_poissonScaleEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i)
    (hx_mean : (1 / (n : ℝ)) * (∑ i : Fin n, x i) = 1 / 2)
    (Y : Fin n → Ω → ℕ)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩) P) :
    (∫ ω, poissonScaleEstimator n (fun i ↦ (Y i ω : ℝ)) ∂P) = α := by
  simp_rw [poissonScaleEstimator_def]
  have hint : ∀ i : Fin n, Integrable (fun ω ↦ (Y i ω : ℝ)) P :=
    fun i ↦ (poisson_natCast_moments (hY i)).2.1
  have hmean : ∀ i : Fin n, (∫ ω, (Y i ω : ℝ) ∂P) = α * x i :=
    fun i ↦ (poisson_natCast_moments (hY i)).2.2.1
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hmean, ← Finset.mul_sum]
  calc
    (2 / (n : ℝ)) * (α * ∑ i : Fin n, x i)
      = 2 * α * ((1 / (n : ℝ)) * ∑ i : Fin n, x i) := by ring
    _ = 2 * α * (1 / 2) := by rw [hx_mean]
    _ = α := by ring

/-- Exact variance of `poissonScaleEstimator`: for mutually independent Poisson observations
$Y_i \sim \mathrm{Poisson}(\alpha x_i)$ with $\alpha \ge 0$, $x_i \ge 0$, and
$\frac{1}{n} \sum_{i=1}^n x_i = \frac{1}{2}$,
$\mathrm{Var}(\hat{\alpha}) = \frac{2\alpha}{n}$. -/
theorem variance_poissonScaleEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i)
    (hx_mean : (1 / (n : ℝ)) * (∑ i : Fin n, x i) = 1 / 2)
    {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩) P) :
    Var[fun ω ↦ poissonScaleEstimator n (fun i ↦ (Y i ω : ℝ)); P] = 2 * α / (n : ℝ) := by
  let X : Fin n → Ω → ℝ := fun i ω ↦ (Y i ω : ℝ)
  have hmem : ∀ i : Fin n, MemLp (X i) 2 P :=
    fun i ↦ (poisson_natCast_moments (hY i)).1
  have hvar : ∀ i : Fin n, Var[X i; P] = α * x i :=
    fun i ↦ (poisson_natCast_moments (hY i)).2.2.2.1
  have hindep_real : iIndepFun X P :=
    hindep.comp (fun _ ↦ Nat.cast) (fun _ ↦ by fun_prop)
  have hfun :
      (fun ω ↦ poissonScaleEstimator n (fun i ↦ (Y i ω : ℝ))) =
        fun ω ↦ (2 / (n : ℝ)) * (∑ i ∈ (Finset.univ : Finset (Fin n)), X i) ω := by
    ext ω
    simp [poissonScaleEstimator_def, X, Finset.sum_apply]
  rw [hfun, variance_const_mul,
    IndepFun.variance_sum (fun i _ ↦ hmem i) (fun i _ j _ hij ↦ hindep_real.indepFun hij)]
  simp_rw [hvar, ← Finset.mul_sum]
  calc
    (2 / (n : ℝ)) ^ 2 * (α * ∑ i : Fin n, x i)
      = (4 * α / (n : ℝ)) * ((1 / (n : ℝ)) * ∑ i : Fin n, x i) := by ring
    _ = (4 * α / (n : ℝ)) * (1 / 2) := by rw [hx_mean]
    _ = 2 * α / (n : ℝ) := by ring

/-- Exact $L^2$ estimation risk of `poissonScaleEstimator`: under mutually independent
$Y_i \sim \mathrm{Poisson}(\alpha x_i)$ with $\alpha \ge 0$, $x_i \ge 0$, and
$\frac{1}{n} \sum_{i=1}^n x_i = \frac{1}{2}$,
$\mathbb{E}[(\hat{\alpha} - \alpha)^2] = \frac{2\alpha}{n}$. -/
theorem integral_sub_sq_poissonScaleEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i)
    (hx_mean : (1 / (n : ℝ)) * (∑ i : Fin n, x i) = 1 / 2)
    {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩) P) :
    (∫ ω, (poissonScaleEstimator n (fun i ↦ (Y i ω : ℝ)) - α) ^ 2 ∂P) = 2 * α / (n : ℝ) := by
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i : Fin n, (Y i ω : ℝ)) P :=
    Finset.aemeasurable_fun_sum Finset.univ
      (fun i _ ↦ (poisson_natCast_moments (hY i)).1.aemeasurable)
  have hmeas : AEMeasurable (fun ω ↦ poissonScaleEstimator n (fun i ↦ (Y i ω : ℝ))) P := by
    simp_rw [poissonScaleEstimator_def]
    exact hmeas_sum.const_mul (2 / (n : ℝ))
  have hv := variance_poissonScaleEstimator hα x hx hx_mean hindep hY
  rw [variance_eq_integral hmeas, integral_poissonScaleEstimator hα x hx hx_mean Y hY] at hv
  exact hv

/-! ### 4. Normalized Poisson residual MSE decompositions -/

/-- Pointwise normalized Poisson residual MSE decomposition: for any $\alpha > 0$, clean signal
$x \in \mathbb{R}^n$, observation $y \in \mathbb{R}^n$, and denoised estimate
$\hat{x} \in \mathbb{R}^n$,
$\frac{1}{n} \|\frac{1}{\alpha} y - \hat{x}\|_2^2 =
\frac{1}{n \alpha^2} \|y - \alpha x\|_2^2 + \frac{1}{n} \|x - \hat{x}\|_2^2 +
\frac{2}{n \alpha} \langle y - \alpha x, x - \hat{x}\rangle$. -/
theorem poisson_residual_mse_pointwise {n : ℕ} {α : ℝ} (hα : 0 < α)
    (x y xhat : EuclideanSpace ℝ (Fin n)) :
    perSymbolMSE n ((1 / α) • y) xhat =
      (1 / ((n : ℝ) * α ^ 2)) * ‖y - α • x‖ ^ 2 + perSymbolMSE n x xhat +
        (2 / ((n : ℝ) * α)) * ⟪y - α • x, x - xhat⟫_ℝ := by
  simp only [perSymbolMSE_def]
  have hsub : (1 / α) • y - xhat = (1 / α) • (y - α • x) + (x - xhat) := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hα.ne', one_smul]
    abel
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    inner_smul_left, RCLike.conj_to_real]
  field_simp [hα.ne']
  ring

/-- Expected normalized Poisson residual MSE decomposition: under count observations
$Y_i \sim \mathrm{Poisson}(\alpha x_i)$ with $\alpha > 0$, $x_i \ge 0$, and
$y(\omega) = Y(\omega) \in \mathbb{R}^n$,
$\frac{1}{n} \mathbb{E}\left[\left\|\frac{1}{\alpha} y - \hat{x}\right\|_2^2\right] =
\frac{1}{n \alpha} \sum_{i=1}^n x_i + \frac{1}{n} \mathbb{E}[\|x - \hat{x}\|_2^2] +
\frac{2}{n \alpha} \mathbb{E}[\langle y - \alpha x, x - \hat{x}\rangle]$. -/
theorem poisson_residual_mse_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i)
    (Y : Fin n → Ω → ℕ)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hx i)⟩) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hint_err : Integrable (fun ω ↦ ‖x - xhat ω‖ ^ 2) P)
    (hint_cross : Integrable
      (fun ω ↦ ⟪WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - α • x, x - xhat ω⟫_ℝ) P) :
    (1 / (n : ℝ)) *
        (∫ ω, ‖(1 / α) • WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - xhat ω‖ ^ 2 ∂P) =
      (1 / ((n : ℝ) * α)) * (∑ i : Fin n, x i) +
        (1 / (n : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
        (2 / ((n : ℝ) * α)) *
          ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - α • x, x - xhat ω⟫_ℝ ∂P := by
  let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ (Y i ω : ℝ)
  have hY_sq_int : ∀ i : Fin n, Integrable (fun ω ↦ ((Y i ω : ℝ) - α * x i) ^ 2) P :=
    fun i ↦ (poisson_natCast_moments (hY i)).2.2.2.2.1
  have hY_sq_val : ∀ i : Fin n, (∫ ω, ((Y i ω : ℝ) - α * x i) ^ 2 ∂P) = α * x i :=
    fun i ↦ (poisson_natCast_moments (hY i)).2.2.2.2.2
  have hnorm_eq :
      (fun ω ↦ ‖y ω - α • x‖ ^ 2) = fun ω ↦ ∑ i : Fin n, ((Y i ω : ℝ) - α * x i) ^ 2 := by
    ext ω
    rw [norm_sub_sq_eq_sum]
    rfl
  have hint_noise : Integrable (fun ω ↦ ‖y ω - α • x‖ ^ 2) P := by
    rw [hnorm_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hY_sq_int i
  have hint_noise_val :
      (∫ ω, ‖y ω - α • x‖ ^ 2 ∂P) = α * ∑ i : Fin n, x i := by
    rw [hnorm_eq, integral_finsetSum Finset.univ fun i _ ↦ hY_sq_int i]
    simp_rw [hY_sq_val, ← Finset.mul_sum]
  have hpoint :
      (fun ω ↦ ‖(1 / α) • y ω - xhat ω‖ ^ 2) =
        fun ω ↦ ((1 / α ^ 2) * ‖y ω - α • x‖ ^ 2 + ‖x - xhat ω‖ ^ 2) +
          (2 / α) * ⟪y ω - α • x, x - xhat ω⟫_ℝ := by
    ext ω
    have hsub : (1 / α) • y ω - xhat ω = (1 / α) • (y ω - α • x) + (x - xhat ω) := by
      rw [smul_sub, smul_smul, one_div_mul_cancel hα.ne', one_smul]
      abel
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      inner_smul_left, RCLike.conj_to_real]
    ring
  change (1 / (n : ℝ)) * (∫ ω, ‖(1 / α) • y ω - xhat ω‖ ^ 2 ∂P) = _
  rw [hpoint,
    integral_add ((hint_noise.const_mul (1 / α ^ 2)).fun_add hint_err)
      (hint_cross.const_mul (2 / α)),
    integral_add (hint_noise.const_mul (1 / α ^ 2)) hint_err,
    integral_const_mul, integral_const_mul, hint_noise_val]
  have hlead : (1 / (n : ℝ)) * ((1 / α ^ 2) * (α * ∑ i : Fin n, x i)) =
      (1 / ((n : ℝ) * α)) * ∑ i : Fin n, x i := by
    field_simp [hα.ne']
  linear_combination hlead

/-- Bounded-estimator specialization of `poisson_residual_mse_expectation`: when `xhat` is strongly
measurable and uniformly bounded in distance to $x$, both integrability hypotheses hold
automatically. -/
theorem poisson_residual_mse_expectation_of_bdd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i)
    (Y : Fin n → Ω → ℕ)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hx i)⟩) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hxhat_meas : AEStronglyMeasurable xhat P)
    (hbdd : ∃ M, ∀ ω, ‖x - xhat ω‖ ≤ M) :
    (1 / (n : ℝ)) *
        (∫ ω, ‖(1 / α) • WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - xhat ω‖ ^ 2 ∂P) =
      (1 / ((n : ℝ) * α)) * (∑ i : Fin n, x i) +
        (1 / (n : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
        (2 / ((n : ℝ) * α)) *
          ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - α • x, x - xhat ω⟫_ℝ ∂P := by
  rcases hbdd with ⟨M, hM⟩
  have hv_int : ∀ i : Fin n, Integrable (fun ω ↦ (Y i ω : ℝ) - α * x i) P :=
    fun i ↦ ((poisson_natCast_moments (hY i)).2.1).sub (integrable_const (α * x i))
  have hint := integrable_err_and_inner_of_norm_sub_le x (fun i ω ↦ (Y i ω : ℝ) - α * x i)
    hv_int xhat hxhat_meas (le_max_right M 0) (fun ω ↦ (hM ω).trans (le_max_left M 0))
  have hsub_lp :
      ∀ ω, WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - α • x =
        WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ) - α * x i) := by
    intro ω
    ext i
    rfl
  have hint_cross :
      Integrable (fun ω ↦ ⟪WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - α • x, x - xhat ω⟫_ℝ) P := by
    simpa only [hsub_lp] using hint.2
  exact poisson_residual_mse_expectation hα x hx Y hY xhat hint.1 hint_cross

/-- Finite-codebook specialization of `poisson_residual_mse_expectation`: for any lossy compression
code $C$ and strongly measurable codebook-valued estimator
$\hat{x}(\omega) \in C.\mathrm{codebook}$, the expected normalized Poisson residual MSE
decomposition holds with no extra integrability assumptions. -/
theorem poisson_residual_mse_expectation_of_codebook
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 < α)
    (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i)
    (Y : Fin n → Ω → ℕ)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hx i)⟩) P)
    (xhat : Ω → EuclideanSpace ℝ (Fin n))
    (hxhat_meas : AEStronglyMeasurable xhat P)
    (hxhat_mem : ∀ ω, xhat ω ∈ C.codebook) :
    (1 / (n : ℝ)) *
        (∫ ω, ‖(1 / α) • WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - xhat ω‖ ^ 2 ∂P) =
      (1 / ((n : ℝ) * α)) * (∑ i : Fin n, x i) +
        (1 / (n : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
        (2 / ((n : ℝ) * α)) *
          ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) - α • x, x - xhat ω⟫_ℝ ∂P :=
  poisson_residual_mse_expectation_of_bdd hα x hx Y hY xhat hxhat_meas
    (exists_norm_sub_le_of_mem_codebook C x hxhat_mem)

/-- Under the mean-$1/2$ normalization $\frac{1}{n} \sum_{i=1}^n x_i = \frac{1}{2}$, the leading
variance term $\frac{1}{n \alpha} \sum_{i=1}^n x_i$ in the normalized Poisson residual MSE
decomposition equals $\frac{1}{2\alpha}$. -/
theorem poisson_residual_mse_leading_eq_one_div_two_alpha
    {n : ℕ} {α : ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hx_mean : (1 / (n : ℝ)) * (∑ i : Fin n, x i) = 1 / 2) :
    (1 / ((n : ℝ) * α)) * (∑ i : Fin n, x i) = 1 / (2 * α) := by
  calc
    (1 / ((n : ℝ) * α)) * (∑ i : Fin n, x i)
      = (1 / α) * ((1 / (n : ℝ)) * ∑ i : Fin n, x i) := by ring
    _ = (1 / α) * (1 / 2) := by rw [hx_mean]
    _ = 1 / (2 * α) := by ring

/-! ### 5. Counterexample to omitting $1/\alpha$ in the Poisson residual cross term -/

/-- Concrete `Poisson(1)` counterexample ($n = 1$, $\alpha = 2 > 0$, clean signal $x_0 = 1/2 \in
(1/4, 3/4) \subset (0, 1)$ with sample mean $1/2$, observation $Y_0 \sim \mathrm{Poisson}(1)$, and
rescaled estimator $\hat{x}_0(\omega) = \omega / 2$) demonstrating that the true normalized
residual MSE equals $0$, whereas replacing the cross-term prefactor $\frac{2}{n\alpha}$ by
$\frac{2}{n}$ yields $-1/2 \ne 0$. -/
theorem poisson_residual_mse_printed_cross_term_counterexample :
    let α : ℝ := 2
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    let P : Measure ℕ := poissonMeasure 1
    let Y : Fin 1 → ℕ → ℕ := fun _ ω ↦ ω
    let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 (fun i : Fin 1 ↦ (Y i ω : ℝ))
    let xhat : ℕ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (1 / α) • y ω
    0 < α ∧
      InOpenBox (1 / 4) (3 / 4) x ∧
      (1 / (1 : ℝ)) * (∑ i : Fin 1, x i) = 1 / 2 ∧
      (∀ i : Fin 1, HasLaw (Y i) (poissonMeasure ⟨α * x i, by positivity⟩) P) ∧
      (1 / (1 : ℝ)) * (∫ ω, ‖(1 / α) • y ω - xhat ω‖ ^ 2 ∂P) = 0 ∧
      (1 / ((1 : ℝ) * α)) * (∑ i : Fin 1, x i) +
          (1 / (1 : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
          (2 / (1 : ℝ)) * (∫ ω, ⟪y ω - α • x, x - xhat ω⟫_ℝ ∂P) = -1 / 2 ∧
      (1 / (1 : ℝ)) * (∫ ω, ‖(1 / α) • y ω - xhat ω‖ ^ 2 ∂P) ≠
        (1 / ((1 : ℝ) * α)) * (∑ i : Fin 1, x i) +
          (1 / (1 : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
          (2 / (1 : ℝ)) * (∫ ω, ⟪y ω - α • x, x - xhat ω⟫_ℝ ∂P) := by
  intro α x P Y y xhat
  have hlaw_id : HasLaw (fun ω : ℕ ↦ ω) (poissonMeasure 1) P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmom := poisson_natCast_moments hlaw_id
  have hint_sq : Integrable (fun ω : ℕ ↦ ((ω : ℝ) - 1) ^ 2) P := by
    simpa using hmom.2.2.2.2.1
  have hval_sq : (∫ ω : ℕ, ((ω : ℝ) - 1) ^ 2 ∂P) = 1 := by
    simpa using hmom.2.2.2.2.2
  have hlhs : (1 / (1 : ℝ)) * (∫ ω, ‖(1 / α) • y ω - xhat ω‖ ^ 2 ∂P) = 0 := by
    dsimp [xhat]
    simp
  have herr_eq : (fun ω : ℕ ↦ ‖x - xhat ω‖ ^ 2) = fun ω : ℕ ↦ (1 / 4) * ((ω : ℝ) - 1) ^ 2 := by
    ext ω
    rw [norm_sub_sq_eq_sum]
    simp only [Fin.sum_univ_one]
    change ((1 / 2 : ℝ) - (1 / 2) * (ω : ℝ)) ^ 2 = (1 / 4) * ((ω : ℝ) - 1) ^ 2
    ring
  have hinner_eq :
      (fun ω : ℕ ↦ ⟪y ω - α • x, x - xhat ω⟫_ℝ) =
        fun ω : ℕ ↦ (-1 / 2) * ((ω : ℝ) - 1) ^ 2 := by
    ext ω
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_one]
    change ((1 / 2 : ℝ) - (1 / 2) * (ω : ℝ)) * ((ω : ℝ) - 2 * (1 / 2)) =
      (-1 / 2) * ((ω : ℝ) - 1) ^ 2
    ring
  have hrhs :
      (1 / ((1 : ℝ) * α)) * (∑ i : Fin 1, x i) +
          (1 / (1 : ℝ)) * (∫ ω, ‖x - xhat ω‖ ^ 2 ∂P) +
          (2 / (1 : ℝ)) * (∫ ω, ⟪y ω - α • x, x - xhat ω⟫_ℝ ∂P) = -1 / 2 := by
    rw [herr_eq, hinner_eq, integral_const_mul, integral_const_mul, hval_sq]
    simp only [Fin.sum_univ_one]
    change (1 / ((1 : ℝ) * 2)) * (1 / 2) + (1 / (1 : ℝ)) * ((1 / 4) * 1) +
      (2 / (1 : ℝ)) * ((-1 / 2) * 1) = -1 / 2
    norm_num
  refine ⟨by norm_num [α], ?_, ?_, ?_, hlhs, hrhs, ?_⟩
  · rw [inOpenBox_iff]
    intro i
    change (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4
    norm_num
  · simp only [Fin.sum_univ_one]
    change (1 / (1 : ℝ)) * (1 / 2) = 1 / 2
    norm_num
  · intro i
    have hr : (⟨α * x i, by positivity⟩ : ℝ≥0) = 1 := by
      ext
      change (2 : ℝ) * (1 / 2) = 1
      norm_num
    rw [hr]
    exact hlaw_id
  · rw [hlhs, hrhs]
    norm_num

end

end Papers.arxiv_2506_12693

end
