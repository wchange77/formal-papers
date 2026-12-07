module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simen Gaure, Stefanos Koffas, Stjepan
   Picek, Sondre Rønjom, "$$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert
   Channels", arXiv:2405.15652, https://arxiv.org/abs/2405.15652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_15652.BinarySplitting

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Anomaly Detection Test and Sample-Complexity Bounds (`arXiv:2405.15652`, Sections 4–5)

Formalizes the information-deviation anomaly detector (`sec:tests`, `main.tex:203-220`) and the
statistical-distance / sample-complexity bounds (`sec:experiments`, `main.tex:236-248`) from
`main.tex`:

- Section 4 random variables `h_n = -log₂ p_k^n` (`tokenInfo`), `D_n = H_n - h_n`
  (`infoDeviation`), and `D = (1 / N) ∑_n D_n` (`avgInfoDeviation`) on the product probability
  space `(Cslib.Probability.PMF.pi φ).toMeasure`.
- Exact mean `𝔼[D] = 0` (`integral_avgInfoDeviation_eq_zero`, `main.tex:210`), exact variance
  `Var(D) = (1 / N²) ∑_n Var(h_n) = (1 / N²) ∑_n (𝔼[h_n²] - 𝔼[h_n]²)`
  (`variance_avgInfoDeviation_eq`, `main.tex:211-215`), log-base invariance of the `z`-score, and
  discrete Chebyshev tail bound (`chebyshev_avgInfoDeviation`).
- Exact Gaussian two-sided `p`-value tail identity
  `P(|d| ≥ |D̂|) = 2 (1 - Φ(|D̂| / σ))` (`gaussianReal_abs_ge_eq_anomalyPValue`, `main.tex:219`)
  and exact `Uniform(0, 1)` null distribution of Gaussian `p`-values
  (`gaussianReal_anomalyPValue_le_eq`, `main.tex:246`).
- Section 5 Goldreich `O(ε⁻²)` distinguishing sample-complexity upper bound via Hoeffding's
  inequality (`scheffeDistinguisher_error_P_le`, `scheffeDistinguisher_error_Q_le`,
  `scheffeDistinguisher_sample_complexity`, `main.tex:236`).
- Section 5 `N`-token indistinguishability lower bounds (`dist_pi_stegoPMF_le`,
  `dist_pi_oneStepSplitPMF_le`, `main.tex:236-237`), establishing the `δ ≪ N⁻¹/²` safe-rate
  regime.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Papers.arxiv_2405_15652

/-! ### Section 4: Information Deviation Statistic, Mean, and Variance (`main.tex:206-216`) -/

section AnomalyStatistic

variable {α : Type*}

private theorem measurable_of_finite_singleton [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Measurable f := by
  intro s _
  exact (Set.toFinite _).measurableSet

private theorem memLp_two_of_finite [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) : MemLp f 2 μ := by
  let _ := Fintype.ofFinite α
  let B : ℝ := ∑ a : α, |f a|
  refine MeasureTheory.memLp_of_bounded (a := -B) (b := B)
    (Filter.Eventually.of_forall fun a ↦ ?_)
    (measurable_of_finite_singleton f).aestronglyMeasurable 2
  have hle : |f a| ≤ B :=
    Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ a)
  exact abs_le.mp hle

private theorem integral_pmf_eq_sum [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = ∑ a : α, (p a).toReal * f a := by
  have hint : Integrable f p.toMeasure := (memLp_two_of_finite p.toMeasure f).integrable one_le_two
  rw [MeasureTheory.integral_fintype hint]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)]

/-- Product probability distribution of `N` independent token draws `φ_1, …, φ_N`
(`main.tex:206-210`). -/
noncomputable def tokenSequencePMF [Finite α] {N : ℕ} (φ : Fin N → PMF α) : PMF (Fin N → α) :=
  Cslib.Probability.PMF.pi φ

/-- Random variable `h_n(ω) = -log₂ p_{ω_n}^n`: self-information of the `n`-th sampled token
(`main.tex:209`). -/
noncomputable def tokenInfo {N : ℕ} (φ : Fin N → PMF α) (n : Fin N) (ω : Fin N → α) : ℝ :=
  tokenSurprisal (φ n) (ω n)

/-- Random variable `D_n(ω) = H_n - h_n(ω)`: deviation of the `n`-th token's information from the
entropy `H_n` of `φ_n` (`main.tex:209`). -/
noncomputable def infoDeviation [Finite α] {N : ℕ} (φ : Fin N → PMF α) (n : Fin N)
    (ω : Fin N → α) : ℝ :=
  tokenEntropy (φ n) - tokenInfo φ n ω

/-- Sample-average information deviation `D(ω) = (1 / N) ∑_n (H_n - h_n(ω))` (`main.tex:210`). -/
noncomputable def avgInfoDeviation [Finite α] {N : ℕ} (φ : Fin N → PMF α) (ω : Fin N → α) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, infoDeviation φ n ω

/-- Second moment `𝔼[h_n²] = ∑_k p_k^n (-log₂ p_k^n)²` of token information (`main.tex:214`). -/
noncomputable def expectedTokenInfoSq [Fintype α] {N : ℕ} (φ : Fin N → PMF α) (n : Fin N) : ℝ :=
  ∑ a : α, (φ n a).toReal * (tokenSurprisal (φ n) a) ^ 2

/-- Closed-form variance `σ² = (1 / N²) ∑_n (𝔼[h_n²] - 𝔼[h_n]²)` of `D` (`main.tex:214`). -/
noncomputable def avgInfoDeviationVariance [Fintype α] {N : ℕ} (φ : Fin N → PMF α) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ n : Fin N, (expectedTokenInfoSq φ n - (tokenEntropy (φ n)) ^ 2)

/-- For an i.i.d. sequence of `N` copies of a single token distribution `Q`, the variance of `D`
decays as `(1 / N) · Var(h(Q))` (`main.tex:214`). -/
theorem avgInfoDeviationVariance_const [Fintype α] {N : ℕ} (Q : PMF α) :
    avgInfoDeviationVariance (fun _ : Fin N ↦ Q) =
      (N : ℝ)⁻¹ * (∑ a : α, (Q a).toReal * (tokenSurprisal Q a) ^ 2 - (tokenEntropy Q) ^ 2) := by
  rw [avgInfoDeviationVariance]
  simp only [expectedTokenInfoSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hNr]

/-- Expected token information equals the Shannon entropy: `𝔼[h_n] = H_n` (`main.tex:209`). -/
theorem integral_tokenInfo_eq_entropy [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {N : ℕ} (φ : Fin N → PMF α) (n : Fin N) :
    ∫ ω, tokenInfo φ n ω ∂(tokenSequencePMF φ).toMeasure = tokenEntropy (φ n) := by
  let _ := Fintype.ofFinite α
  rw [integral_pmf_eq_sum]
  change ∑ ω : Fin N → α, (Cslib.Probability.PMF.pi φ ω).toReal * tokenSurprisal (φ n) (ω n) = _
  rw [Cslib.Probability.PMF.sum_pi_mul_eval φ n (fun a ↦ tokenSurprisal (φ n) a)]
  exact (Cslib.Probability.PMF.entropy_eq_sum_surprisal (φ n)).symm

/-- Each deviation `D_n = H_n - h_n` has mean `0` (`main.tex:209-210`). -/
theorem integral_infoDeviation_eq_zero [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {N : ℕ} (φ : Fin N → PMF α) (n : Fin N) :
    ∫ ω, infoDeviation φ n ω ∂(tokenSequencePMF φ).toMeasure = 0 := by
  have hint : Integrable (tokenInfo φ n) (tokenSequencePMF φ).toMeasure :=
    (memLp_two_of_finite (tokenSequencePMF φ).toMeasure (tokenInfo φ n)).integrable one_le_two
  simp only [infoDeviation]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_tokenInfo_eq_entropy, sub_self]

/-- Mean of the average deviation statistic (`main.tex:210`): `μ = 𝔼[D] = 0`. -/
theorem integral_avgInfoDeviation_eq_zero [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (φ : Fin N → PMF α) :
    ∫ ω, avgInfoDeviation φ ω ∂(tokenSequencePMF φ).toMeasure = 0 := by
  let _ := Fintype.ofFinite α
  simp only [avgInfoDeviation]
  rw [integral_const_mul, integral_pmf_eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ n : Fin N,
      ∑ ω : Fin N → α, ((tokenSequencePMF φ) ω).toReal * infoDeviation φ n ω = 0 := fun n ↦ by
    rw [← integral_pmf_eq_sum, integral_infoDeviation_eq_zero]
  simp_rw [← Finset.mul_sum, hzero, Finset.sum_const_zero, mul_zero]

/-- Single-token variance identity (`main.tex:213-214`):
`Var(D_n) = Var(h_n) = 𝔼[h_n²] - 𝔼[h_n]²`. -/
theorem variance_tokenSurprisal_eq [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {N : ℕ} (φ : Fin N → PMF α) (n : Fin N) :
    Var[fun a ↦ tokenSurprisal (φ n) a; (φ n).toMeasure] =
      expectedTokenInfoSq φ n - (tokenEntropy (φ n)) ^ 2 := by
  have hmem := memLp_two_of_finite (φ n).toMeasure (fun a ↦ tokenSurprisal (φ n) a)
  rw [ProbabilityTheory.variance_eq_sub hmem, integral_pmf_eq_sum, integral_pmf_eq_sum,
    tokenEntropy_eq_sum_surprisal]
  simp only [Pi.pow_apply, expectedTokenInfoSq]

/-- Exact variance of the average deviation statistic (`main.tex:211-215`):
`Var(D) = (1 / N²) ∑_n Var(h_n) = (1 / N²) ∑_n (𝔼[h_n²] - 𝔼[h_n]²)`. -/
theorem variance_avgInfoDeviation_eq [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {N : ℕ} (φ : Fin N → PMF α) :
    Var[avgInfoDeviation φ; (tokenSequencePMF φ).toMeasure] = avgInfoDeviationVariance φ := by
  have hpi : (tokenSequencePMF φ).toMeasure = Measure.pi (fun n ↦ (φ n).toMeasure) :=
    Cslib.Probability.PMF.toMeasure_pi φ
  have hmem : ∀ n : Fin N,
      MemLp (fun a : α ↦ tokenEntropy (φ n) - tokenSurprisal (φ n) a) 2 (φ n).toMeasure := fun n ↦
    memLp_two_of_finite (φ n).toMeasure _
  have hfun : (fun ω : Fin N → α ↦ ∑ n : Fin N, infoDeviation φ n ω) =
      ∑ n : Fin N, fun ω : Fin N → α ↦ tokenEntropy (φ n) - tokenSurprisal (φ n) (ω n) := by
    ext ω
    simp [infoDeviation, tokenInfo]
  change Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, infoDeviation φ n ω; (tokenSequencePMF φ).toMeasure] =
    avgInfoDeviationVariance φ
  rw [ProbabilityTheory.variance_const_mul, hfun, hpi, ProbabilityTheory.variance_sum_pi hmem,
    inv_pow, avgInfoDeviationVariance]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmeas : AEStronglyMeasurable (fun a ↦ tokenSurprisal (φ n) a) (φ n).toMeasure :=
    (measurable_of_finite_singleton _).aestronglyMeasurable
  rw [ProbabilityTheory.variance_const_sub hmeas, variance_tokenSurprisal_eq]

/-- `avgInfoDeviationVariance` is always nonnegative. -/
theorem avgInfoDeviationVariance_nonneg [Fintype α] {N : ℕ} (φ : Fin N → PMF α) :
    0 ≤ avgInfoDeviationVariance φ := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [← variance_avgInfoDeviation_eq]
  exact ProbabilityTheory.variance_nonneg _ _

/-- Discrete Chebyshev tail bound on `avgInfoDeviation` under the null hypothesis:
for any `t > 0` and positive standard deviation `σ = √(avgInfoDeviationVariance φ) > 0`,
`P(|D| ≥ t σ) ≤ 1 / t²`. -/
theorem chebyshev_avgInfoDeviation [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {N : ℕ} (φ : Fin N → PMF α) {t : ℝ} (ht : 0 < t)
    (hvar : 0 < avgInfoDeviationVariance φ) :
    (tokenSequencePMF φ).toMeasure
        {ω | t * Real.sqrt (avgInfoDeviationVariance φ) ≤ |avgInfoDeviation φ ω|} ≤
      ENNReal.ofReal (1 / t ^ 2) := by
  set σ : ℝ := Real.sqrt (avgInfoDeviationVariance φ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have hmem := memLp_two_of_finite (tokenSequencePMF φ).toMeasure (avgInfoDeviation φ)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (mul_pos ht hσ)
  rw [integral_avgInfoDeviation_eq_zero, variance_avgInfoDeviation_eq] at hcheb
  have hset : {ω | t * σ ≤ |avgInfoDeviation φ ω - 0|} = {ω | t * σ ≤ |avgInfoDeviation φ ω|} := by
    simp
  rw [hset] at hcheb
  have hratio : avgInfoDeviationVariance φ / (t * σ) ^ 2 = 1 / t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hvar.le]
    field_simp [hvar.ne', ht.ne']
  rwa [hratio] at hcheb

end AnomalyStatistic

/-! ### Section 4: `z`-Score, Log-Base Invariance, Gaussian `p`-Value, and Null Uniformity
(`main.tex:219, 246`) -/

section GaussianPValue

/-- Standard normal cumulative distribution function `Φ(x) = cdf (gaussianReal 0 1) x`
(`main.tex:219`). -/
noncomputable def standardNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Two-sided Gaussian `p`-value `p(z) = 2 (1 - Φ(z))` (`main.tex:219`). -/
noncomputable def twoSidedPValue (z : ℝ) : ℝ :=
  2 * (1 - standardNormalCdf z)

/-- Anomaly `z`-score `z = |D̂| / σ` (`main.tex:219`). -/
noncomputable def anomalyZScore (dHat sigma : ℝ) : ℝ :=
  |dHat| / sigma

/-- Anomaly `p`-value `p = 2 (1 - Φ(|D̂| / σ))` (`main.tex:219`). -/
noncomputable def anomalyPValue (dHat sigma : ℝ) : ℝ :=
  twoSidedPValue (anomalyZScore dHat sigma)

/-- Positive scaling (such as changing the logarithm base between `log₂` and `ln` between
Sections 2 and 4) leaves `anomalyZScore` and `anomalyPValue` strictly invariant. -/
theorem anomalyZScore_scale_invariant {c : ℝ} (hc : 0 < c) (dHat sigma : ℝ) :
    anomalyZScore (c * dHat) (c * sigma) = anomalyZScore dHat sigma := by
  rw [anomalyZScore, anomalyZScore, abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Log-base invariance of `anomalyPValue`. -/
theorem anomalyPValue_scale_invariant {c : ℝ} (hc : 0 < c) (dHat sigma : ℝ) :
    anomalyPValue (c * dHat) (c * sigma) = anomalyPValue dHat sigma := by
  rw [anomalyPValue, anomalyPValue, anomalyZScore_scale_invariant hc]

/-- `twoSidedPValue 0 = 1`. -/
@[simp] theorem twoSidedPValue_zero : twoSidedPValue 0 = 1 := by
  rw [twoSidedPValue, standardNormalCdf, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- `twoSidedPValue z > 0` for all real `z`. -/
theorem twoSidedPValue_pos (z : ℝ) : 0 < twoSidedPValue z := by
  rw [twoSidedPValue, standardNormalCdf]
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z]

/-- For `z ≥ 0`, `twoSidedPValue z ≤ 1`. -/
theorem twoSidedPValue_le_one {z : ℝ} (hz : 0 ≤ z) : twoSidedPValue z ≤ 1 := by
  rw [twoSidedPValue, standardNormalCdf]
  have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
  linarith

/-- `twoSidedPValue` is strictly decreasing on `ℝ`. -/
theorem strictAnti_twoSidedPValue : StrictAnti twoSidedPValue := by
  intro x y hxy
  rw [twoSidedPValue, twoSidedPValue, standardNormalCdf, standardNormalCdf]
  have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy
  linarith

/-- `twoSidedPValue` is continuous on `ℝ`. -/
theorem continuous_twoSidedPValue : Continuous twoSidedPValue := by
  have hcdf : Continuous standardNormalCdf :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  exact continuous_const.mul (continuous_const.sub hcdf)

/-- As `z → +∞`, `twoSidedPValue z → 0`. -/
theorem tendsto_twoSidedPValue_atTop : Tendsto twoSidedPValue atTop (𝓝 0) := by
  have hcdf : Tendsto standardNormalCdf atTop (𝓝 1) := ProbabilityTheory.tendsto_cdf_atTop _
  have hlim : Tendsto (fun z ↦ 2 * (1 - standardNormalCdf z)) atTop (𝓝 (2 * (1 - 1))) :=
    (tendsto_const_nhds.sub hcdf).const_mul (2 : ℝ)
  change Tendsto (fun z ↦ 2 * (1 - standardNormalCdf z)) atTop (𝓝 0)
  simpa using hlim

/-- Exact two-sided Gaussian tail identity (`main.tex:219`): for `D ∼ N(0, σ²)` with `σ > 0`,
`P(|D| ≥ |D̂|) = 2 (1 - Φ(|D̂| / σ)) = anomalyPValue D̂ σ`. -/
theorem gaussianReal_abs_ge_eq_anomalyPValue {σ : ℝ} (hσ : 0 < σ) (dHat : ℝ) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {d : ℝ | |dHat| ≤ |d|} =
      anomalyPValue dHat σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hval : (v : ℝ) = 0 := congrArg NNReal.toReal h
    have hsq : σ ^ 2 = 0 := hval
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  rcases eq_or_ne dHat 0 with rfl | hne
  · simp only [abs_zero, abs_nonneg, ofPred_true, probReal_univ, anomalyPValue, anomalyZScore,
      zero_div, twoSidedPValue_zero]
  · have habs_pos : 0 < |dHat| := abs_pos.mpr hne
    have hset : {d : ℝ | |dHat| ≤ |d|} = Iic (-|dHat|) ∪ Ici |dHat| := by
      ext d
      simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (by linarith)
      · intro h
        rcases h with h1 | h2
        · exact Or.inr (by linarith)
        · exact Or.inl h2
    have hdisj : Disjoint (Iic (-|dHat|)) (Ici |dHat|) :=
      Set.disjoint_left.mpr fun d hd1 hd2 ↦ by
        simp only [mem_Iic, mem_Ici] at hd1 hd2
        linarith
    rw [hset, measureReal_union hdisj measurableSet_Ici,
      ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (-|dHat|),
      TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 hv |dHat|,
      hsqrt, sub_zero, zero_sub, neg_div,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rw [anomalyPValue, twoSidedPValue, anomalyZScore, standardNormalCdf]
    ring

/-- Exact `Uniform(0, 1)` null distribution of Gaussian `p`-values (`main.tex:246`, QQ-plots):
for `D ∼ N(0, σ²)` with `σ > 0` and any significance level `α ∈ [0, 1]`,
`P(anomalyPValue D σ ≤ α) = α`. -/
theorem gaussianReal_anomalyPValue_le_eq {σ : ℝ} (hσ : 0 < σ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {d : ℝ | anomalyPValue d σ ≤ α} = α := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · have hempty : {d : ℝ | anomalyPValue d σ ≤ 0} = ∅ := by
      ext d
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact twoSidedPValue_pos _
    rw [hempty, measureReal_empty]
  · rcases eq_or_lt_of_le hα1 with rfl | _
    · have huniv : {d : ℝ | anomalyPValue d σ ≤ 1} = univ := by
        ext d
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact twoSidedPValue_le_one (div_nonneg (abs_nonneg d) hσ.le)
      rw [huniv]
      exact probReal_univ (μ := ProbabilityTheory.gaussianReal 0 v)
    · have hex : ∃ z₀ : ℝ, 0 ≤ z₀ ∧ twoSidedPValue z₀ = α := by
        have hlt : ∃ M : ℝ, 0 ≤ M ∧ twoSidedPValue M < α := by
          have hev := (tendsto_order.mp tendsto_twoSidedPValue_atTop).2 α hα0_pos
          rw [Filter.eventually_atTop] at hev
          obtain ⟨M, hM⟩ := hev
          exact ⟨max M 0, le_max_right _ _, hM (max M 0) (le_max_left _ _)⟩
        obtain ⟨M, hM0, hMlt⟩ := hlt
        have hivt := intermediate_value_Icc' hM0 continuous_twoSidedPValue.continuousOn
        have hmem : α ∈ Icc (twoSidedPValue M) (twoSidedPValue 0) := by
          rw [twoSidedPValue_zero]
          exact ⟨hMlt.le, hα1⟩
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hivt hmem
        exact ⟨z₀, hz₀_mem.1, hz₀_eq⟩
      obtain ⟨z₀, hz₀_nonneg, hz₀_eq⟩ := hex
      have hset : {d : ℝ | anomalyPValue d σ ≤ α} = {d : ℝ | |z₀ * σ| ≤ |d|} := by
        ext d
        simp only [mem_ofPred_eq, anomalyPValue, anomalyZScore, ← hz₀_eq]
        rw [strictAnti_twoSidedPValue.le_iff_ge, abs_of_nonneg (mul_nonneg hz₀_nonneg hσ.le),
          le_div_iff₀ hσ]
      rw [hset, gaussianReal_abs_ge_eq_anomalyPValue hσ (z₀ * σ), anomalyPValue, anomalyZScore,
        abs_of_nonneg (mul_nonneg hz₀_nonneg hσ.le), mul_div_cancel_right₀ z₀ hσ.ne', hz₀_eq]

end GaussianPValue

/-! ### Section 5: Goldreich `O(ε⁻²)` Sample Complexity and `N`-Token Indistinguishability
(`main.tex:236-245`) -/

section SampleComplexity

variable {α : Type*}

/-- Scheffé / Neyman–Pearson optimal distinguishing event `{a | Q(a) < P(a)}` for two finite
distributions `P` and `Q`. -/
def scheffeEvent (P Q : PMF α) : Set α :=
  {a : α | (Q a).toReal < (P a).toReal}

/-- Empirical-frequency threshold distinguisher on `N` i.i.d. samples (`main.tex:236`): outputs
`true` (guess `P`) iff the empirical count of `scheffeEvent P Q` is at least the midpoint
`N * (P(A) + Q(A)) / 2`. -/
noncomputable def scheffeDistinguisher (P Q : PMF α) (N : ℕ) (ω : Fin N → α) : Bool := by
  classical
  let A := scheffeEvent P Q
  let count : ℝ := ∑ j : Fin N, if ω j ∈ A then (1 : ℝ) else 0
  let threshold : ℝ := (N : ℝ) * ((P.toOuterMeasure A).toReal + (Q.toOuterMeasure A).toReal) / 2
  exact decide (threshold ≤ count)

/-- Exact mass gap on `scheffeEvent P Q` equals statistical distance `dist P Q`. -/
theorem scheffeEvent_mass_gap [Fintype α] (P Q : PMF α) :
    (P.toOuterMeasure (scheffeEvent P Q)).toReal - (Q.toOuterMeasure (scheffeEvent P Q)).toReal =
      dist P Q := by
  classical
  rw [Cslib.Probability.PMF.dist_eq_sum_filter_lt P Q,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : (Q a).toReal < (P a).toReal
  · simp [scheffeEvent, h]
  · simp [scheffeEvent, h]

/-- False-negative error bound for `scheffeDistinguisher` under `P^N` (`main.tex:236`):
`P^N(scheffeDistinguisher = false) ≤ exp (-N · dist(P, Q)² / 2)`. -/
theorem scheffeDistinguisher_error_P_le [Fintype α] (P Q : PMF α) (N : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ P)).toOuterMeasure
        {ω | scheffeDistinguisher P Q N ω = false}).toReal ≤
      Real.exp (-(N : ℝ) * (dist P Q) ^ 2 / 2) := by
  classical
  let A := scheffeEvent P Q
  let score : Fin N → α → ℝ := fun _ a ↦ if a ∈ A then 1 else 0
  have hscore : ∀ (i : Fin N) (a : α), a ∈ P.support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; simp only [score]; split_ifs <;> norm_num
  have hmean : ∀ i : Fin N, ∑ a : α, (P a).toReal * score i a = (P.toOuterMeasure A).toReal := by
    intro _
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hgap := scheffeEvent_mass_gap P Q
  have hsub : {ω : Fin N → α | scheffeDistinguisher P Q N ω = false} ⊆
      {ω : Fin N → α | ∑ i : Fin N, score i (ω i) ≤
        (∑ i : Fin N, ∑ a : α, (P a).toReal * score i a) -
          (Fintype.card (Fin N) : ℝ) * (dist P Q / 2)} := by
    intro ω hω
    simp only [mem_ofPred_eq, scheffeDistinguisher, decide_eq_false_iff_not, not_le] at hω
    simp only [mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmid : (N : ℝ) * (P.toOuterMeasure A).toReal - (N : ℝ) * (dist P Q / 2) =
        (N : ℝ) * ((P.toOuterMeasure A).toReal + (Q.toOuterMeasure A).toReal) / 2 := by
      rw [← hgap]
      ring
    rw [hmid]
    exact hω.le
  have hmono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ P)).toOuterMeasure
          {ω | scheffeDistinguisher P Q N ω = false}).toReal ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ P)).toOuterMeasure
          {ω | ∑ i : Fin N, score i (ω i) ≤
            (∑ i : Fin N, ∑ a : α, (P a).toReal * score i a) -
              (Fintype.card (Fin N) : ℝ) * (dist P Q / 2)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (OuterMeasure.mono _ hsub)
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (p := fun _ : Fin N ↦ P) score hscore (div_nonneg (dist_nonneg (x := P) (y := Q)) zero_le_two)
  have hexp : -2 * (Fintype.card (Fin N) : ℝ) * (dist P Q / 2) ^ 2 =
      -(N : ℝ) * (dist P Q) ^ 2 / 2 := by
    simp only [Fintype.card_fin]
    ring
  rw [hexp] at hhoeff
  exact hmono.trans hhoeff

/-- False-positive error bound for `scheffeDistinguisher` under `Q^N` (`main.tex:236`):
`Q^N(scheffeDistinguisher = true) ≤ exp (-N · dist(P, Q)² / 2)`. -/
theorem scheffeDistinguisher_error_Q_le [Fintype α] (P Q : PMF α) (N : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ Q)).toOuterMeasure
        {ω | scheffeDistinguisher P Q N ω = true}).toReal ≤
      Real.exp (-(N : ℝ) * (dist P Q) ^ 2 / 2) := by
  classical
  let A := scheffeEvent P Q
  let score : Fin N → α → ℝ := fun _ a ↦ if a ∈ A then 1 else 0
  have hscore : ∀ (i : Fin N) (a : α), a ∈ Q.support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; simp only [score]; split_ifs <;> norm_num
  have hmean : ∀ i : Fin N, ∑ a : α, (Q a).toReal * score i a = (Q.toOuterMeasure A).toReal := by
    intro _
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hgap := scheffeEvent_mass_gap P Q
  have hsub : {ω : Fin N → α | scheffeDistinguisher P Q N ω = true} ⊆
      {ω : Fin N → α | (∑ i : Fin N, ∑ a : α, (Q a).toReal * score i a) +
          (Fintype.card (Fin N) : ℝ) * (dist P Q / 2) ≤ ∑ i : Fin N, score i (ω i)} := by
    intro ω hω
    simp only [mem_ofPred_eq, scheffeDistinguisher, decide_eq_true_eq] at hω
    simp only [mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmid : (N : ℝ) * (Q.toOuterMeasure A).toReal + (N : ℝ) * (dist P Q / 2) =
        (N : ℝ) * ((P.toOuterMeasure A).toReal + (Q.toOuterMeasure A).toReal) / 2 := by
      rw [← hgap]
      ring
    rw [hmid]
    exact hω
  have hmono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ Q)).toOuterMeasure
          {ω | scheffeDistinguisher P Q N ω = true}).toReal ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ Q)).toOuterMeasure
          {ω | (∑ i : Fin N, ∑ a : α, (Q a).toReal * score i a) +
              (Fintype.card (Fin N) : ℝ) * (dist P Q / 2) ≤
                ∑ i : Fin N, score i (ω i)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (OuterMeasure.mono _ hsub)
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (p := fun _ : Fin N ↦ Q) score hscore (div_nonneg (dist_nonneg (x := P) (y := Q)) zero_le_two)
  have hexp : -2 * (Fintype.card (Fin N) : ℝ) * (dist P Q / 2) ^ 2 =
      -(N : ℝ) * (dist P Q) ^ 2 / 2 := by
    simp only [Fintype.card_fin]
    ring
  rw [hexp] at hhoeff
  exact hmono.trans hhoeff

/-- Goldreich's `O(ε⁻²)` distinguishing sample complexity (`main.tex:236`): given two finite
distributions with statistical distance `ε = dist P Q > 0` and any target error tolerance
`η ∈ (0, 1]`, `N ≥ 2 log(2 / η) / ε²` samples suffice for `scheffeDistinguisher` to achieve
distinguishing advantage at least `1 - η`. -/
theorem scheffeDistinguisher_sample_complexity [Fintype α] (P Q : PMF α) {N : ℕ} {η : ℝ}
    (hdist : 0 < dist P Q) (hη : 0 < η)
    (hN : 2 * Real.log (2 / η) / (dist P Q) ^ 2 ≤ (N : ℝ)) :
    1 - η ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ P)).toOuterMeasure
          {ω | scheffeDistinguisher P Q N ω = true}).toReal -
        ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ Q)).toOuterMeasure
          {ω | scheffeDistinguisher P Q N ω = true}).toReal := by
  have hcompl :
      {ω : Fin N → α | scheffeDistinguisher P Q N ω = true}ᶜ =
        {ω : Fin N → α | scheffeDistinguisher P Q N ω = false} := by
    ext ω
    simp
  have hP_sum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ P))
    {ω | scheffeDistinguisher P Q N ω = true}
  rw [hcompl] at hP_sum
  have hP_err := scheffeDistinguisher_error_P_le P Q N
  have hQ_err := scheffeDistinguisher_error_Q_le P Q N
  have hexp_le : 2 * Real.exp (-(N : ℝ) * (dist P Q) ^ 2 / 2) ≤ η := by
    have hmul : 2 * Real.log (2 / η) ≤ (N : ℝ) * (dist P Q) ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hdist)] at hN
    have hlog : -(N : ℝ) * (dist P Q) ^ 2 / 2 ≤ Real.log (η / 2) := by
      have hinv : Real.log (η / 2) = -Real.log (2 / η) := by
        rw [Real.log_div hη.ne' two_ne_zero, Real.log_div two_ne_zero hη.ne']
        ring
      linarith
    have hle : Real.exp (-(N : ℝ) * (dist P Q) ^ 2 / 2) ≤ η / 2 := by
      calc Real.exp (-(N : ℝ) * (dist P Q) ^ 2 / 2)
          ≤ Real.exp (Real.log (η / 2)) := Real.exp_le_exp.mpr hlog
        _ = η / 2 := Real.exp_log (div_pos hη two_pos)
    linarith
  linarith

/-- Multi-token indistinguishability bound for recursive Algorithm 1 across `N` independent token
distributions `φ : Fin N → PMF α` (`main.tex:187-189, 236-237`):
`dist (pi (stegoPMF ∘ φ)) (pi φ) ≤ √((∑_n expectedEncodedBits (φ n)) · log 2 · (1 - H_s))`. -/
theorem dist_pi_stegoPMF_le [Fintype α] [DecidableEq α] {N : ℕ}
    (φ : Fin N → PMF α) {H_s : ℝ}
    (part : Fin N → Finset α → Option (Finset α × Finset α))
    (hpart : ∀ n : Fin N, IsValidPartitioner (φ n) H_s (part n))
    (hHs_close : 1 - H_s ≤ 1 / (4 * Real.log 2)) :
    dist (Cslib.Probability.PMF.pi (fun n ↦ stegoPMF (φ n) (part n)))
        (Cslib.Probability.PMF.pi φ) ≤
      Real.sqrt ((∑ n : Fin N, expectedEncodedBits (φ n) (part n)) * Real.log 2 * (1 - H_s)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hsupp : ∀ n : Fin N, (stegoPMF (φ n) (part n)).support ⊆ (φ n).support := fun n ↦
    (support_stegoPMF (φ n) (part n) (hpart n)).subset
  have hpinsker := Cslib.Probability.PMF.dist_pi_le_sqrt_sum_klDiv_div_two hsupp
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_le :
      (∑ n : Fin N,
        (InformationTheory.klDiv (stegoPMF (φ n) (part n)).toMeasure (φ n).toMeasure).toReal) / 2 ≤
        (∑ n : Fin N, expectedEncodedBits (φ n) (part n)) * Real.log 2 * (1 - H_s) := by
    have hpt : ∀ n : Fin N,
        (InformationTheory.klDiv (stegoPMF (φ n) (part n)).toMeasure (φ n).toMeasure).toReal ≤
          expectedEncodedBits (φ n) (part n) * (2 * Real.log 2 * (1 - H_s)) := by
      intro n
      have hkl := klDiv_stegoPMF_le (φ n) (part n) (hpart n) hHs_close
      have hmul := (div_le_iff₀ hlog).mp hkl
      linarith
    have htot := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hpt n
    rw [← Finset.sum_mul] at htot
    linarith
  exact hpinsker.trans (Real.sqrt_le_sqrt hsum_le)

/-- Multi-token `√N · δ` indistinguishability bound for single-split encoding (`main.tex:236-237`):
if each of `N` independent token distributions is split with bias `|1/2 - ∑ P₀| ≤ δ ≤ 1 / (2 √2)`,
then the joint statistical distance over `N` tokens is at most `√(2 N) · δ`, justifying the
`δ < N⁻¹/²` safe-rate threshold. -/
theorem dist_pi_oneStepSplitPMF_le [Fintype α] [DecidableEq α] {N : ℕ}
    (φ : Fin N → PMF α) (S₀ S₁ : Fin N → Finset α)
    (hdisj : ∀ n, Disjoint (S₀ n) (S₁ n))
    (hcov : ∀ n, (φ n).support ⊆ (S₀ n ∪ S₁ n : Finset α))
    (h₀ : ∀ n, ∃ a ∈ (S₀ n : Set α), a ∈ (φ n).support)
    (h₁ : ∀ n, ∃ a ∈ (S₁ n : Set α), a ∈ (φ n).support)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_small : (2 * δ) ^ 2 ≤ 1 / 2)
    (hbias : ∀ n, |1 / 2 - subsetMass (φ n) (S₀ n)| ≤ δ) :
    dist (Cslib.Probability.PMF.pi (fun n ↦ oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)))
        (Cslib.Probability.PMF.pi φ) ≤
      Real.sqrt (2 * (N : ℝ)) * δ := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hsupp : ∀ n : Fin N,
      (oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)).support ⊆ (φ n).support := fun n ↦
    (support_oneStepSplitPMF (φ n) (hdisj n) (hcov n) (h₀ n) (h₁ n)).subset
  have hpinsker := Cslib.Probability.PMF.dist_pi_le_sqrt_sum_klDiv_div_two hsupp
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_le :
      (∑ n : Fin N,
        (InformationTheory.klDiv
          (oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)).toMeasure
          (φ n).toMeasure).toReal) / 2 ≤
        2 * (N : ℝ) * δ ^ 2 := by
    have hpt : ∀ n : Fin N,
        (InformationTheory.klDiv
          (oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)).toMeasure
          (φ n).toMeasure).toReal ≤ 4 * δ ^ 2 := by
      intro n
      have hsum1 : subsetMass (φ n) (S₀ n) + subsetMass (φ n) (S₁ n) = 1 := by
        rw [← subsetMass_union_of_disjoint (φ n) (hdisj n)]
        exact subsetMass_eq_one_of_support_subset (φ n) (hcov n)
      set diff : ℝ := subsetMass (φ n) (S₁ n) - subsetMass (φ n) (S₀ n)
      have hdiff_abs : |diff| ≤ 2 * δ := by
        have heq : diff = 2 * (1 / 2 - subsetMass (φ n) (S₀ n)) := by linarith
        rw [heq, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [hbias n]
      have hdiff_sq : diff ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [← sq_abs diff]
        nlinarith [abs_nonneg diff, hdiff_abs]
      have hkl_bits := klDiv_oneStepSplitPMF_eq (φ n) (hdisj n) (hcov n) (h₀ n) (h₁ n)
      have hcachin := cachinKLBits_le_sq_div_log_two (hdiff_sq.trans hδ_small)
      have hkl_le :
          (InformationTheory.klDiv
            (oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)).toMeasure
            (φ n).toMeasure).toReal / Real.log 2 ≤ diff ^ 2 / Real.log 2 := by
        rwa [hkl_bits]
      have hnats :
          (InformationTheory.klDiv
            (oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)).toMeasure
            (φ n).toMeasure).toReal ≤ diff ^ 2 :=
        (div_le_div_iff_of_pos_right hlog).mp hkl_le
      linarith [hdiff_sq]
    have htot := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hpt n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    linarith
  calc dist (Cslib.Probability.PMF.pi (fun n ↦ oneStepSplitPMF (φ n) (S₀ n) (S₁ n) (h₀ n) (h₁ n)))
          (Cslib.Probability.PMF.pi φ)
      ≤ Real.sqrt (2 * (N : ℝ) * δ ^ 2) := hpinsker.trans (Real.sqrt_le_sqrt hsum_le)
    _ = Real.sqrt (2 * (N : ℝ)) * δ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0]

end SampleComplexity

end Papers.arxiv_2405_15652
