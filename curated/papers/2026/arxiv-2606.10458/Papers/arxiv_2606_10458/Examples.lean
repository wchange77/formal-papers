module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Minimum Distortion Quantization
   with Specified Output Distribution", arXiv:2606.10458 (v1), https://arxiv.org/abs/2606.10458v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10458.Defs
public import Papers.arxiv_2606_10458.MainTheorem
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section IV Examples and Applications

This module formalizes the analytical examples and information-theoretic applications in Section IV
of Aolin Xu, *Minimum Distortion Quantization with Specified Output Distribution*
(`arXiv:2606.10458v1`), verified under standard Lean axioms:

1. **Section IV.A — Gaussian input**: quantile scaling $Q_W(u) = \mu + s \Phi^{-1}(u)$ and the
   truncated quantile integral
   $\int_a^b Q_W(u)\,du = \mu(b - a) + s(\varphi(\Phi^{-1}(a)) - \varphi(\Phi^{-1}(b)))$.
2. **Section IV.B — Uniform input**: permutation-invariant partition objective and MMSE formula
   $\frac{(b - a)^2}{12}\sum_{i=0}^{k-1} p_i^3 \ge \frac{(b - a)^2}{12k^2}$, with equality at
   `PMF.uniformFintype (Fin k)`.
3. **Section IV.C — Uniform output**: permutation invariance of the contiguous partition objective,
   maximal output entropy $\log k$, deterministic-quantizer identity $I(W; f(W)) = H(f(W))$, and
   mutual information maximization $I(W; f(W)) = \log k$.
4. **Section IV.D — Explicit control of output entropy**: exact realization of target output
   entropy $H(f(W)) = H(p)$ and characterization of the $\log k$ maximum.

## Main declarations

* `Papers.arxiv_2606_10458.gaussianReal_quantile_eq`,
  `Papers.arxiv_2606_10458.setIntegral_gaussianReal_quantile`
* `Papers.arxiv_2606_10458.uniformMeasure_partitionObjective_contiguousPartition`,
  `Papers.arxiv_2606_10458.uniformMeasure_contiguousPartition_mmse_eq`,
  `Papers.arxiv_2606_10458.uniformMeasure_mmse_ge_uniform`,
  `Papers.arxiv_2606_10458.uniformMeasure_mmse_uniformFintype_eq`
* `Papers.arxiv_2606_10458.uniformFintype_partitionObjective_perm_invariant`,
  `Papers.arxiv_2606_10458.uniformFintype_shannonEntropyRVReal_eq_log`,
  `Papers.arxiv_2606_10458.deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal`,
  `Papers.arxiv_2606_10458.deterministic_quantizer_mutualInfoRV_le_log`,
  `Papers.arxiv_2606_10458.uniformFintype_quantizer_maximizes_mutualInfoRV`
* `Papers.arxiv_2606_10458.quantizer_shannonEntropyRVReal_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2606_10458.quantizer_shannonEntropyRVReal_le_log`,
  `Papers.arxiv_2606_10458.quantizer_shannonEntropyRVReal_eq_log_iff`

## Source correspondence

* Section IV.A (`quantization.tex`, lines 487–492): `gaussianReal_quantile_eq`,
  `setIntegral_gaussianReal_quantile`.
* Section IV.B (`quantization.tex`, lines 497–506):
  `uniformMeasure_partitionObjective_contiguousPartition`,
  `uniformMeasure_contiguousPartition_mmse_eq`, `uniformMeasure_mmse_ge_uniform`,
  `uniformMeasure_mmse_uniformFintype_eq`.
* Section IV.C (`quantization.tex`, lines 512–520, Eq. (45)):
  `uniformFintype_partitionObjective_perm_invariant`,
  `uniformFintype_shannonEntropyRVReal_eq_log`,
  `deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal`,
  `deterministic_quantizer_mutualInfoRV_le_log`,
  `uniformFintype_quantizer_maximizes_mutualInfoRV`.
* Section IV.D (`quantization.tex`, lines 522–525):
  `quantizer_shannonEntropyRVReal_eq_pmfShannonEntropyReal`,
  `quantizer_shannonEntropyRVReal_le_log`, `quantizer_shannonEntropyRVReal_eq_log_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Interval
open Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_10458

/-! ### Section IV.A: Gaussian input -/

section GaussianInput

/-- Quantile scaling for a nondegenerate Gaussian law: for $s > 0$ and $u \in (0, 1)$,
$Q_{\mathcal{N}(\mu, s^2)}(u) = \mu + s \Phi^{-1}(u)$. -/
theorem gaussianReal_quantile_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) :
    (ProbabilityTheory.gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩).quantile u =
      μ + s * (ProbabilityTheory.gaussianReal 0 1).quantile u := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv : v ≠ 0 := by
    intro hv0
    have hsq : s ^ 2 = 0 := congrArg NNReal.toReal hv0
    exact hs.ne' (sq_eq_zero_iff.mp hsq)
  have hsqrt : √(v : ℝ) = s := Real.sqrt_sq hs.le
  let q := (ProbabilityTheory.gaussianReal μ v).quantile u
  let q₀ := (ProbabilityTheory.gaussianReal 0 1).quantile u
  have hiff : ∀ x : ℝ, q ≤ x ↔ μ + s * q₀ ≤ x := by
    intro x
    rw [MeasureTheory.Measure.quantile_le_iff _ hu0 hu1,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x, hsqrt,
      ← MeasureTheory.Measure.quantile_le_iff _ hu0 hu1]
    constructor
    · intro hle
      have hmul : q₀ * s ≤ x - μ := (le_div_iff₀ hs).mp hle
      linarith
    · intro hle
      refine (le_div_iff₀ hs).mpr ?_
      linarith
  exact le_antisymm ((hiff (μ + s * q₀)).mpr le_rfl) ((hiff q).mp le_rfl)

private lemma hasDerivAt_neg_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (fun t ↦ -ProbabilityTheory.gaussianPDFReal 0 1 t)
      (x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg
  convert hd using 1
  simp only [NNReal.coe_one, sub_zero, div_one]
  ring

private lemma continuous_gaussianPDFReal_zero_one :
    Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  fun_prop

/-- Closed-form integral of the Gaussian quantile function over $(a, b) \subset (0, 1)$:
$\int_a^b Q_{\mathcal{N}(\mu, s^2)}(u)\,du = \mu(b - a) + s(\varphi(\Phi^{-1}(a)) -
\varphi(\Phi^{-1}(b)))$. -/
theorem setIntegral_gaussianReal_quantile (μ : ℝ) {s : ℝ} (hs : 0 < s) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    ∫ u in Set.Ioo a b,
        (ProbabilityTheory.gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩).quantile u =
      μ * (b - a) +
        s * (ProbabilityTheory.gaussianPDFReal 0 1
            ((ProbabilityTheory.gaussianReal 0 1).quantile a) -
          ProbabilityTheory.gaussianPDFReal 0 1
            ((ProbabilityTheory.gaussianReal 0 1).quantile b)) := by
  let γ₀ := ProbabilityTheory.gaussianReal 0 1
  let Φ := ProbabilityTheory.cdf γ₀
  let φ := ProbabilityTheory.gaussianPDFReal 0 1
  have hcongr :
      ∫ u in Set.Ioo a b, (ProbabilityTheory.gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩).quantile u =
        ∫ u in Set.Ioo a b, (μ + s * γ₀.quantile u) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    exact gaussianReal_quantile_eq μ hs (ha0.trans hu.1) (hu.2.trans hb1)
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  have hint_q : IntervalIntegrable γ₀.quantile volume a b := by
    refine (MeasureTheory.Measure.monotoneOn_quantile γ₀).mono ?_ |>.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Set.Icc_subset_Ioo ha0 hb1
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_q.const_mul s),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hΦ_deriv : ∀ x, HasDerivAt Φ (φ x) x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hΦ_deriv x).continuousAt
  have hΦ_mono : StrictMono Φ := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have ha1 : a < 1 := hab.trans_lt hb1
  have hb0 : 0 < b := ha0.trans_le hab
  let x₁ := γ₀.quantile a
  let x₂ := γ₀.quantile b
  have hΦx₁ : Φ x₁ = a := MeasureTheory.Measure.cdf_quantile γ₀ hΦ_cont ha0 ha1
  have hΦx₂ : Φ x₂ = b := MeasureTheory.Measure.cdf_quantile γ₀ hΦ_cont hb0 hb1
  have hq_cont : ContinuousOn γ₀.quantile (Φ '' [[x₁, x₂]]) := by
    refine (MeasureTheory.Measure.continuousOn_quantile γ₀
      (hΦ_mono.strictMonoOn _)).mono ?_
    rintro _ ⟨x, _, rfl⟩
    exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  have hcov : (∫ x in x₁..x₂, (γ₀.quantile ∘ Φ) x * φ x) = ∫ u in Φ x₁..Φ x₂, γ₀.quantile u :=
    intervalIntegral.integral_comp_mul_deriv' (fun x _ ↦ hΦ_deriv x)
      continuous_gaussianPDFReal_zero_one.continuousOn hq_cont
  rw [hΦx₁, hΦx₂] at hcov
  have hcomp_eq : (∫ x in x₁..x₂, (γ₀.quantile ∘ Φ) x * φ x) = ∫ x in x₁..x₂, x * φ x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hx_mem : ProbabilityTheory.cdf γ₀ x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
    dsimp only [Function.comp_apply, Φ]
    rw [MeasureTheory.Measure.quantile_cdf γ₀ (hΦ_mono.strictMonoOn _) hx_mem]
  have hftc : (∫ x in x₁..x₂, x * φ x) = -φ x₂ - -φ x₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_neg_gaussianPDFReal_zero_one x)
      ((continuous_id.mul continuous_gaussianPDFReal_zero_one).intervalIntegrable x₁ x₂)
  rw [← hcov, hcomp_eq, hftc]
  ring

end GaussianInput

/-! ### Section IV.B: Uniform input -/

section UniformInput

private lemma hasDerivAt_affine_antideriv (a b u : ℝ) :
    HasDerivAt (fun t ↦ a * t + (b - a) * (t ^ 2 / 2)) (a + (b - a) * u) u := by
  have h1 : HasDerivAt (fun t ↦ a * t) (a * 1) u := (hasDerivAt_id u).const_mul a
  have h2 : HasDerivAt (fun t ↦ (b - a) * (t ^ 2 / 2)) ((b - a) * ((2 * u ^ 1) / 2)) u :=
    ((hasDerivAt_pow 2 u).div_const 2).const_mul (b - a)
  convert h1.add h2 using 1
  ring

private lemma quantile_uniformMeasure_eq {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure a b).quantile u = a + (b - a) * u := by
  let μ := TauCeti.Probability.uniformMeasure a b
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have huniv_int : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by
    rw [TauCeti.Probability.integral_uniformMeasure hab.le (fun _ : ℝ ↦ (1 : ℝ)),
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hba]
  have huniv : μ Set.univ = 1 := by
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real] at huniv_int
    have hne_top : μ Set.univ ≠ ⊤ := by
      intro htop
      rw [htop] at huniv_int
      have h0 : (⊤ : ℝ≥0∞).toReal = 0 := by simp
      linarith
    have h1_ne_top : (1 : ℝ≥0∞) ≠ ⊤ := by simp
    rw [← ENNReal.toReal_one] at huniv_int
    exact (ENNReal.toReal_eq_toReal_iff' hne_top h1_ne_top).mp huniv_int
  have : IsProbabilityMeasure μ := ⟨huniv⟩
  have hcdf : ∀ x : ℝ, ProbabilityTheory.cdf μ x =
      (b - a)⁻¹ * ∫ _ in Set.Ioc a b ∩ Set.Iic x, (1 : ℝ) := by
    intro x
    rw [ProbabilityTheory.cdf_eq_real,
      ← MeasureTheory.integral_indicator_one measurableSet_Iic,
      TauCeti.Probability.integral_uniformMeasure hab.le ((Set.Iic x).indicator 1),
      intervalIntegral.integral_of_le hab.le,
      MeasureTheory.setIntegral_indicator measurableSet_Iic, smul_eq_mul]
    rfl
  let q := μ.quantile u
  have hiff : ∀ x : ℝ, q ≤ x ↔ a + (b - a) * u ≤ x := by
    intro x
    rw [MeasureTheory.Measure.quantile_le_iff μ hu.1 hu.2, hcdf x]
    rcases le_or_gt x a with hxa | hax
    · have hemp : Set.Ioc a b ∩ Set.Iic x = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hw _
        linarith
      rw [hemp, MeasureTheory.setIntegral_empty, mul_zero]
      constructor
      · intro hu0
        linarith [hu.1]
      · intro hle
        have hpos : 0 < (b - a) * u := mul_pos (sub_pos.mpr hab) hu.1
        linarith
    · rcases le_or_gt b x with hbx | hxb
      · have hsub : Set.Ioc a b ∩ Set.Iic x = Set.Ioc a b := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, and_iff_left_iff_imp]
          intro hw
          exact hw.2.trans hbx
        rw [hsub, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
          inv_mul_cancel₀ hba]
        constructor
        · intro _
          have hlt : a + (b - a) * u < a + (b - a) * 1 := by
            linarith [mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr hab)]
          linarith
        · intro _
          exact hu.2.le
      · have hsub : Set.Ioc a b ∩ Set.Iic x = Set.Ioc a x := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          constructor
          · rintro ⟨⟨haw, _⟩, hwx⟩; exact ⟨haw, hwx⟩
          · rintro ⟨haw, hwx⟩; exact ⟨⟨haw, hwx.trans hxb.le⟩, hwx⟩
        rw [hsub, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hax.le),
          ← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hab)]
        constructor <;> intro h <;> linarith
  exact le_antisymm ((hiff (a + (b - a) * u)).mpr le_rfl) ((hiff q).mp le_rfl)

private lemma setIntegral_uniformMeasure_quantile_contiguousPartition {a b : ℝ} (hab : a < b)
    {k : ℕ} (p : PMF (Fin k)) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    ∫ u in contiguousPartition p σ i, (TauCeti.Probability.uniformMeasure a b).quantile u =
      (p i).toReal *
        (a + (b - a) * (cumProb p σ (σ.symm i).val + cumProb p σ ((σ.symm i).val + 1)) / 2) := by
  set q₀ := cumProb p σ (σ.symm i).val
  set q₁ := cumProb p σ ((σ.symm i).val + 1)
  have hq0 : 0 ≤ q₀ := cumProb_nonneg p σ _
  have hq1 : q₁ ≤ 1 := cumProb_le_one p σ _
  have hq01 : q₀ ≤ q₁ := cumProb_mono p σ (Nat.le_succ _)
  have hdiff : q₁ - q₀ = (p i).toReal := by
    simp only [q₀, q₁, cumProb_succ p σ (σ.symm i).isLt, add_sub_cancel_left, Fin.eta,
      Equiv.apply_symm_apply]
  have hcongr :
      ∫ u in contiguousPartition p σ i, (TauCeti.Probability.uniformMeasure a b).quantile u =
        ∫ u in contiguousPartition p σ i, (a + (b - a) * u) := by
    refine MeasureTheory.setIntegral_congr_fun
      ((isAdmissiblePartition_contiguousPartition p σ).measurableSet i) fun u hu ↦ ?_
    exact quantile_uniformMeasure_eq hab
      ((isAdmissiblePartition_contiguousPartition p σ).subset_Ioo i hu)
  have hae : contiguousPartition p σ i =ᵐ[volume] Set.Ioc q₀ q₁ := by
    rw [contiguousPartition_def, Filter.eventuallyEqSet_iff]
    have hnull : volume ({(0 : ℝ), q₀, q₁} : Set ℝ) = 0 :=
      (Set.toFinite ({(0 : ℝ), q₀, q₁} : Set ℝ)).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨lt_of_le_of_ne hlo (Ne.symm hu.2.1), hhi.le⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨lt_of_le_of_lt hq0 hlo, lt_of_lt_of_le (lt_of_le_of_ne hhi hu.2.2) hq1⟩,
        hlo.le, lt_of_le_of_ne hhi hu.2.2⟩
  rw [hcongr, MeasureTheory.setIntegral_congr_set hae,
    ← intervalIntegral.integral_of_le hq01,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_affine_antideriv a b u)
      (Continuous.intervalIntegrable (by fun_prop) q₀ q₁)]
  have halg :
      (a * q₁ + (b - a) * (q₁ ^ 2 / 2)) - (a * q₀ + (b - a) * (q₀ ^ 2 / 2)) =
        (q₁ - q₀) * (a + (b - a) * (q₀ + q₁) / 2) := by
    ring
  rw [halg, hdiff]

private lemma sum_range_cumProb_sub_pow {k : ℕ} (p : PMF (Fin k)) (σ : Equiv.Perm (Fin k))
    {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range k, (cumProb p σ (r + 1) ^ m - cumProb p σ r ^ m) = 1 := by
  rw [Finset.sum_range_sub (fun r ↦ cumProb p σ r ^ m) k,
    cumProb_of_ge p σ le_rfl, cumProb_zero]
  simp [zero_pow hm.ne']

/-- For a uniform source on $[a, b]$, every permutation-ordered contiguous partition achieves the
same conditional-mean energy objective
$\left(\frac{a+b}{2}\right)^2 + \frac{(b-a)^2}{12}\left(1 - \sum_{i=0}^{k-1} p_i^3\right)$. -/
theorem uniformMeasure_partitionObjective_contiguousPartition {a b : ℝ} (hab : a < b) {k : ℕ}
    (p : PMF (Fin k)) (σ : Equiv.Perm (Fin k)) :
    partitionObjective (TauCeti.Probability.uniformMeasure a b) p
        (contiguousPartition p σ) =
      ((a + b) / 2) ^ 2 + (b - a) ^ 2 / 12 * (1 - ∑ i : Fin k, (p i).toReal ^ 3) := by
  rw [partitionObjective_eq_sum_inv]
  have hterm : ∀ i : Fin k,
      ((p i).toReal)⁻¹ *
          (∫ u in contiguousPartition p σ i,
            (TauCeti.Probability.uniformMeasure a b).quantile u) ^ 2 =
        (p i).toReal *
          (a + (b - a) * (cumProb p σ (σ.symm i).val + cumProb p σ ((σ.symm i).val + 1)) / 2) ^
            2 := by
    intro i
    rw [setIntegral_uniformMeasure_quantile_contiguousPartition hab p σ i]
    by_cases hp : (p i).toReal = 0
    · simp [hp]
    · field_simp [hp]
  simp_rw [hterm]
  rw [← Equiv.sum_comp σ]
  have hperm_term : ∀ r : Fin k,
      (p (σ r)).toReal *
          (a + (b - a) *
            (cumProb p σ (σ.symm (σ r)).val + cumProb p σ ((σ.symm (σ r)).val + 1)) / 2) ^ 2 =
        a ^ 2 * (cumProb p σ (r.val + 1) - cumProb p σ r.val) +
          a * (b - a) * (cumProb p σ (r.val + 1) ^ 2 - cumProb p σ r.val ^ 2) +
          ((b - a) ^ 2 / 3) * (cumProb p σ (r.val + 1) ^ 3 - cumProb p σ r.val ^ 3) -
          ((b - a) ^ 2 / 12) * (p (σ r)).toReal ^ 3 := by
    intro r
    have hpr : (p (σ r)).toReal = cumProb p σ (r.val + 1) - cumProb p σ r.val := by
      rw [cumProb_succ p σ r.isLt, add_sub_cancel_left]
    simp only [Equiv.symm_apply_apply]
    rw [hpr]
    ring
  simp_rw [hperm_term]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun r ↦ cumProb p σ (r + 1) - cumProb p σ r),
    Fin.sum_univ_eq_sum_range (fun r ↦ cumProb p σ (r + 1) ^ 2 - cumProb p σ r ^ 2),
    Fin.sum_univ_eq_sum_range (fun r ↦ cumProb p σ (r + 1) ^ 3 - cumProb p σ r ^ 3),
    Equiv.sum_comp σ (fun i ↦ (p i).toReal ^ 3)]
  have hs1 : ∑ r ∈ Finset.range k, (cumProb p σ (r + 1) - cumProb p σ r) = 1 := by
    simpa only [pow_one] using sum_range_cumProb_sub_pow p σ (Nat.zero_lt_succ 0)
  rw [hs1, sum_range_cumProb_sub_pow p σ (Nat.zero_lt_succ 1),
    sum_range_cumProb_sub_pow p σ (Nat.zero_lt_succ 2)]
  ring

/-- Excess second-moment distortion $\mathbb{E}[W^2] - \sum_{i=0}^{k-1} p_i m_i^2$ for a uniform
source on $[a, b]$ and any permutation-ordered contiguous partition equals
$\frac{(b-a)^2}{12} \sum_{i=0}^{k-1} p_i^3$. -/
theorem uniformMeasure_contiguousPartition_mmse_eq {a b : ℝ} (hab : a < b) {k : ℕ}
    (p : PMF (Fin k)) (σ : Equiv.Perm (Fin k)) :
    (∫ w, w ^ 2 ∂TauCeti.Probability.uniformMeasure a b) -
        partitionObjective (TauCeti.Probability.uniformMeasure a b) p
          (contiguousPartition p σ) =
      (b - a) ^ 2 / 12 * ∑ i : Fin k, (p i).toReal ^ 3 := by
  have hmom2 :
      ∫ w, w ^ 2 ∂TauCeti.Probability.uniformMeasure a b =
        ((a + b) / 2) ^ 2 + (b - a) ^ 2 / 12 := by
    rw [TauCeti.Probability.integral_uniformMeasure hab.le (fun w : ℝ ↦ w ^ 2),
      smul_eq_mul, integral_pow]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hne]
    ring
  rw [hmom2, uniformMeasure_partitionObjective_contiguousPartition hab p σ]
  ring

private lemma sum_pmf_toReal_eq_one {k : ℕ} (p : PMF (Fin k)) :
    ∑ i : Fin k, (p i).toReal = 1 := by
  have htsum : ∑' i : Fin k, p i = ∑ i : Fin k, p i := tsum_fintype _
  have hsum_enn : ∑ i : Fin k, p i = 1 := by
    rw [← htsum, p.tsum_coe]
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hsum_enn, ENNReal.toReal_one]

/-- Equation (44) of Section IV.B: for any target PMF $p$ on $\mathrm{Fin}\,k$ ($k \ge 1$), the
uniform-source contiguous quantization MSE satisfies
$\frac{(b-a)^2}{12 k^2} \le \frac{(b-a)^2}{12}\sum_{i=0}^{k-1} p_i^3$. -/
theorem uniformMeasure_mmse_ge_uniform {a b : ℝ} (hab : a < b) {k : ℕ} [NeZero k]
    (p : PMF (Fin k)) :
    (b - a) ^ 2 / (12 * (k : ℝ) ^ 2) ≤
      (b - a) ^ 2 / 12 * ∑ i : Fin k, (p i).toReal ^ 3 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  let c : ℝ := (k : ℝ)⁻¹
  have hc0 : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg k)
  have hpt : ∀ i : Fin k,
      0 ≤ (p i).toReal ^ 3 - c ^ 3 - 3 * c ^ 2 * ((p i).toReal - c) := by
    intro i
    have hp0 : 0 ≤ (p i).toReal := ENNReal.toReal_nonneg
    have hfac :
        (p i).toReal ^ 3 - c ^ 3 - 3 * c ^ 2 * ((p i).toReal - c) =
          ((p i).toReal - c) ^ 2 * ((p i).toReal + 2 * c) := by
      ring
    rw [hfac]
    positivity
  have hsum_nonneg :
      0 ≤ ∑ i : Fin k, ((p i).toReal ^ 3 - c ^ 3 - 3 * c ^ 2 * ((p i).toReal - c)) :=
    Finset.sum_nonneg fun i _ ↦ hpt i
  have hsum_id :
      (∑ i : Fin k, ((p i).toReal ^ 3 - c ^ 3 - 3 * c ^ 2 * ((p i).toReal - c))) =
        (∑ i : Fin k, (p i).toReal ^ 3) - ((k : ℝ) ^ 2)⁻¹ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_pmf_toReal_eq_one p]
    simp only [c]
    field_simp [hk_ne]
    ring
  have hcube : ((k : ℝ) ^ 2)⁻¹ ≤ ∑ i : Fin k, (p i).toReal ^ 3 := by
    linarith
  have hscale : 0 ≤ (b - a) ^ 2 / 12 := by
    have _ := hab
    positivity
  calc
    (b - a) ^ 2 / (12 * (k : ℝ) ^ 2) = (b - a) ^ 2 / 12 * ((k : ℝ) ^ 2)⁻¹ := by
      ring
    _ ≤ (b - a) ^ 2 / 12 * ∑ i : Fin k, (p i).toReal ^ 3 :=
      mul_le_mul_of_nonneg_left hcube hscale

/-- Equality in Equation (44) holds for the uniform output distribution `PMF.uniformFintype`. -/
theorem uniformMeasure_mmse_uniformFintype_eq {a b : ℝ} (hab : a < b) {k : ℕ} [NeZero k] :
    (b - a) ^ 2 / 12 * ∑ i : Fin k, (PMF.uniformFintype (Fin k) i).toReal ^ 3 =
      (b - a) ^ 2 / (12 * (k : ℝ) ^ 2) := by
  have _ := hab
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hk_ne]

end UniformInput

/-! ### Section IV.C: Uniform output: entropy and information-maximizing quantization -/

section UniformOutput

private lemma cumProb_uniformFintype_eq (k : ℕ) [NeZero k] (σ : Equiv.Perm (Fin k)) (r : ℕ) :
    cumProb (PMF.uniformFintype (Fin k)) σ r =
      cumProb (PMF.uniformFintype (Fin k)) (Equiv.refl _) r := by
  simp [cumProb_def, PMF.uniformFintype_apply]

/-- When the target output distribution is uniform on `Fin k`, the contiguous partition objective
is invariant across all permutations `σ₁, σ₂ : Equiv.Perm (Fin k)`. -/
theorem uniformFintype_partitionObjective_perm_invariant (μ : Measure ℝ) {k : ℕ} [NeZero k]
    (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    partitionObjective μ (PMF.uniformFintype (Fin k))
        (contiguousPartition (PMF.uniformFintype (Fin k)) σ₁) =
      partitionObjective μ (PMF.uniformFintype (Fin k))
        (contiguousPartition (PMF.uniformFintype (Fin k)) σ₂) := by
  rw [partitionObjective_def, partitionObjective_def]
  conv_lhs => rw [← Equiv.sum_comp σ₁]
  conv_rhs => rw [← Equiv.sum_comp σ₂]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcell :
      contiguousPartition (PMF.uniformFintype (Fin k)) σ₁ (σ₁ r) =
        contiguousPartition (PMF.uniformFintype (Fin k)) σ₂ (σ₂ r) := by
    simp only [contiguousPartition_perm_apply, cumProb_uniformFintype_eq]
  simp only [PMF.uniformFintype_apply, partitionCondMean_def]
  rw [hcell]

/-- A random variable distributed uniformly on `Fin k` has Shannon entropy `Real.log k`. -/
theorem uniformFintype_shannonEntropyRVReal_eq_log {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} [NeZero k] {X : Ω → Fin k}
    (hlaw : P.map X = (PMF.uniformFintype (Fin k)).toMeasure) :
    InformationTheory.shannonEntropyRVReal X P = Real.log k := by
  have _ := ‹IsProbabilityMeasure P›
  rw [InformationTheory.shannonEntropyRVReal_def, hlaw,
    InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin k))).mpr rfl,
    Fintype.card_fin]

private lemma mutualInfoRV_self_right_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {k : ℕ}
    {f : ℝ → Fin k} (hf : Measurable f) :
    InformationTheory.mutualInfoRV W (f ∘ W) P =
      InformationTheory.mutualInfoRV (f ∘ W) (f ∘ W) P := by
  have hpair : Measurable fun ω ↦ (W ω, f (W ω)) := hW.prodMk (hf.comp hW)
  have hdiag : Measurable fun ω ↦ (f (W ω), f (W ω)) := (hf.comp hW).prodMk (hf.comp hW)
  have _ : IsProbabilityMeasure (P.map W) :=
    ⟨by simp [Measure.map_apply hW MeasurableSet.univ]⟩
  have _ : IsProbabilityMeasure (P.map (f ∘ W)) :=
    ⟨by simp [Measure.map_apply (hf.comp hW) MeasurableSet.univ]⟩
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (W ω, f (W ω))) :=
    ⟨by simp [Measure.map_apply hpair MeasurableSet.univ]⟩
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (f (W ω), f (W ω))) :=
    ⟨by simp [Measure.map_apply hdiag MeasurableSet.univ]⟩
  set μ := P.map W
  set ν := μ.map f
  have hν_eq : P.map (f ∘ W) = ν := (Measure.map_map hf hW).symm
  have _ : IsProbabilityMeasure ν := hν_eq ▸ ‹IsProbabilityMeasure (P.map (f ∘ W))›
  set σ := P.map fun ω ↦ (W ω, f (W ω))
  set π := μ.prod ν
  set ρ₁ := P.map fun ω ↦ (f (W ω), f (W ω))
  set π₁ := ν.prod ν
  have hπ_map : π.map (Prod.map f id) = π₁ := by
    dsimp only [π, π₁]
    rw [← Measure.map_prod_map μ ν hf measurable_id, Measure.map_id]
  have hρ₁_ac : ρ₁ ≪ π₁ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy ↦ ?_
    have hπxy : π₁ {(x, y)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hxy)) hs0
    dsimp only [π₁] at hπxy
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hπxy
    by_cases heq : x = y
    · subst heq
      have hνx : ν {x} = 0 := by tauto
      have hρle : ρ₁ {(x, x)} ≤ ν {x} := by
        dsimp only [ρ₁]
        rw [Measure.map_apply hdiag (measurableSet_singleton _),
          ← hν_eq, Measure.map_apply (hf.comp hW) (measurableSet_singleton _)]
        exact measure_mono fun ω hω ↦ (Prod.mk.inj hω).1
      rw [hνx] at hρle
      exact le_antisymm hρle bot_le
    · dsimp only [ρ₁]
      rw [Measure.map_apply hdiag (measurableSet_singleton _),
        show (fun ω ↦ (f (W ω), f (W ω))) ⁻¹' ({(x, y)} : Set (Fin k × Fin k)) = ∅ by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
            Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact heq,
        measure_empty]
  have hfit : π.fitLaw (Prod.map f id) ρ₁ = σ := by
    ext s hs
    let slice : Fin k → Set (ℝ × Fin k) :=
      fun y ↦ ((fun w ↦ (w, y)) ⁻¹' s) ×ˢ ({y} : Set (Fin k))
    have hdisj : Pairwise (Disjoint on slice) := fun y₁ y₂ hy ↦
      Set.disjoint_left.mpr fun ⟨w, y⟩ h1 h2 ↦ hy (h1.2.symm.trans h2.2)
    have hmeas : ∀ y : Fin k, MeasurableSet (slice y) := fun y ↦
      (hs.preimage (measurable_id.prodMk measurable_const)).prod (measurableSet_singleton y)
    have hs_decomp : s = ⋃ y : Fin k, slice y := by ext ⟨w, y⟩; simp [slice]
    rw [hs_decomp, measure_iUnion hdisj hmeas, measure_iUnion hdisj hmeas]
    refine tsum_congr fun y ↦ ?_
    let Ay : Set ℝ := (fun w ↦ (w, y)) ⁻¹' s
    have hAy : MeasurableSet Ay := hs.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.fitLaw_def, hπ_map, withDensity_apply _ (hmeas y)]
    dsimp only [π, slice]
    rw [← Measure.prod_restrict,
      MeasureTheory.lintegral_prod (fun a ↦ ρ₁.rnDeriv π₁ (Prod.map f id a))
        ((Measure.measurable_rnDeriv ρ₁ π₁).comp (hf.prodMap measurable_id)).aemeasurable]
    simp_rw [MeasureTheory.lintegral_singleton _ y]
    have hσ_val : σ (Ay ×ˢ ({y} : Set (Fin k))) = μ (Ay ∩ f ⁻¹' {y}) := by
      dsimp only [σ, μ]
      rw [Measure.map_apply hpair (hmeas y),
        Measure.map_apply hW (hAy.inter (hf (measurableSet_singleton y)))]
      congr 1
    rw [hσ_val]
    rcases eq_or_ne (ν {y}) 0 with hy0 | hy_ne
    · have hle : μ (Ay ∩ f ⁻¹' {y}) ≤ ν {y} := by
        dsimp only [ν]; rw [Measure.map_apply hf (measurableSet_singleton y)]
        exact measure_mono Set.inter_subset_right
      rw [hy0] at hle
      simp [hy0, le_antisymm hle bot_le]
    · have hy_top : ν {y} ≠ ∞ := measure_ne_top ν {y}
      have hae_pos : ∀ᵐ w ∂μ, ν {f w} ≠ 0 := by
        rw [ae_iff]
        have hsub : {w | ¬ν {f w} ≠ 0} ⊆
            ⋃ c ∈ Finset.univ.filter (fun c : Fin k ↦ ν {c} = 0), f ⁻¹' {c} := by
          intro w hw
          simp only [not_not, Set.mem_ofPred_eq] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
            Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨f w, hw, rfl⟩
        refine measure_mono_null hsub ?_
        rw [measure_biUnion_finset
          (s := Finset.univ.filter fun c : Fin k ↦ ν {c} = 0)
          (f := fun c : Fin k ↦ f ⁻¹' {c})
          (fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
          (fun c _ ↦ hf (measurableSet_singleton c))]
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [← Measure.map_apply hf (measurableSet_singleton c)]
        exact hc
      have hpiece : ∀ᵐ w ∂μ.restrict Ay,
          ρ₁.rnDeriv π₁ (Prod.map f id (w, y)) * ν {y} = (f ⁻¹' {y}).indicator 1 w := by
        filter_upwards [ae_restrict_of_ae hae_pos] with w hfw_ne
        simp only [Prod.map_apply, id_eq]
        have hπ_ne : π₁ {(f w, y)} ≠ 0 := by
          dsimp only [π₁]; rw [← Set.singleton_prod_singleton, Measure.prod_prod]
          exact mul_ne_zero hfw_ne hy_ne
        by_cases hfw : f w = y
        · subst hfw
          have hρ_val : ρ₁ {(f w, f w)} = ν {f w} := by
            dsimp only [ρ₁]
            rw [Measure.map_apply hdiag (measurableSet_singleton _),
              ← hν_eq, Measure.map_apply (hf.comp hW) (measurableSet_singleton _)]
            congr 1; ext ω; simp
          rw [Measure.rnDeriv_eq_measure_singleton_div hπ_ne (measure_ne_top π₁ _), hρ_val]
          dsimp only [π₁]
          rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.div_eq_inv_mul,
            mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero hy_ne hy_ne)
              (ENNReal.mul_ne_top hy_top hy_top)]
          simp
        · have hρ0 : ρ₁ {(f w, y)} = 0 := by
            dsimp only [ρ₁]
            rw [Measure.map_apply hdiag (measurableSet_singleton _),
              show (fun ω ↦ (f (W ω), f (W ω))) ⁻¹' ({(f w, y)} : Set (Fin k × Fin k)) = ∅ by
                ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
                  Set.mem_empty_iff_false, iff_false, not_and]; rintro h1; rw [h1]; exact hfw,
              measure_empty]
          rw [Measure.rnDeriv_eq_measure_singleton_div hπ_ne (measure_ne_top π₁ _), hρ0,
            ENNReal.zero_div, zero_mul]
          simp [hfw]
      rw [MeasureTheory.lintegral_congr_ae hpiece,
        MeasureTheory.lintegral_indicator_one (hf (measurableSet_singleton y)),
        Measure.restrict_apply (hf (measurableSet_singleton y)), Set.inter_comm]
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
  change InformationTheory.mutualInfo σ = InformationTheory.mutualInfo ρ₁
  have hσ_fst : σ.fst = μ := Measure.map_map measurable_fst hpair
  have hσ_snd : σ.snd = ν := (Measure.map_map measurable_snd hpair).trans hν_eq
  have hρ₁_fst : ρ₁.fst = ν := (Measure.map_map measurable_fst hdiag).trans hν_eq
  have hρ₁_snd : ρ₁.snd = ν := (Measure.map_map measurable_snd hdiag).trans hν_eq
  rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
    hσ_fst, hσ_snd, hρ₁_fst, hρ₁_snd]
  change InformationTheory.klDiv σ π = InformationTheory.klDiv ρ₁ π₁
  rw [← hfit, ← hπ_map, TauCeti.klDiv_fitLaw (hf.prodMap measurable_id) (hπ_map ▸ hρ₁_ac)]

/-- Equation (45) of Section IV.C: for any deterministic measurable quantizer `f : ℝ → Fin k`,
the mutual information between input `W` and output `f ∘ W` equals the output entropy
$I(W; f(W)) = H(f(W))$. -/
theorem deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : Measurable W) {k : ℕ} {f : ℝ → Fin k} (hf : Measurable f) :
    (InformationTheory.mutualInfoRV W (f ∘ W) P).toReal =
      InformationTheory.shannonEntropyRVReal (f ∘ W) P := by
  have hzero : InformationTheory.condEntropyRVReal (f ∘ W) (f ∘ W) P = 0 :=
    InformationTheory.condEntropyRVReal_comp_self measurable_id (hf.comp hW).aemeasurable
  rw [mutualInfoRV_self_right_eq P hW hf,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (hf.comp hW).aemeasurable (hf.comp hW).aemeasurable,
    hzero, sub_zero]

/-- For every measurable quantizer `f : ℝ → Fin k`, the mutual information $I(W; f(W))$ is bounded
above by $\log k$. -/
theorem deterministic_quantizer_mutualInfoRV_le_log {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {k : ℕ}
    {f : ℝ → Fin k} (hf : Measurable f) :
    (InformationTheory.mutualInfoRV W (f ∘ W) P).toReal ≤ Real.log k := by
  have _ : IsProbabilityMeasure (P.map (f ∘ W)) :=
    ⟨by simp [Measure.map_apply (hf.comp hW) MeasurableSet.univ]⟩
  rw [deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal P hW hf,
    InformationTheory.shannonEntropyRVReal_def]
  simpa only [Fintype.card_fin] using
    InformationTheory.shannonEntropyReal_le_log_card (P.map (f ∘ W))

/-- Any measurable quantizer `f : ℝ → Fin k` whose output law `P.map (f ∘ W)` is uniform on
`Fin k` achieves the maximum mutual information $I(W; f(W)) = \log k$. -/
theorem uniformFintype_quantizer_maximizes_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {k : ℕ}
    [NeZero k] {f : ℝ → Fin k} (hf : Measurable f)
    (hlaw : P.map (f ∘ W) = (PMF.uniformFintype (Fin k)).toMeasure) :
    (InformationTheory.mutualInfoRV W (f ∘ W) P).toReal = Real.log k := by
  rw [deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal P hW hf,
    uniformFintype_shannonEntropyRVReal_eq_log P hlaw]

/-- Section IV.C (`quantization.tex`, lines 519–520): when the target output distribution is
uniform on `Fin k`, the closed-form optimal quantizer `f*` from Theorem 1 simultaneously achieves
the maximum mutual information $I(W; f^*(W)) = \log k$ and minimizes $\mathrm{mmse}(W \mid f(W))$
among all deterministic measurable quantizers `f : ℝ → Fin k` that maximize $I(W; f(W))$. -/
theorem uniformFintype_optimalQuantizer_min_mmse_among_max_mutualInfoRV {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW_meas : Measurable W) (hW_L2 : MemLp W 2 P) [NullSingletonClass (P.map W)]
    {k : ℕ} [NeZero k] (σ : Equiv.Perm (Fin k)) :
    let f_star := optimalQuantizer (P.map W) (PMF.uniformFintype (Fin k)) σ
    Measurable f_star ∧
    (InformationTheory.mutualInfoRV W (f_star ∘ W) P).toReal = Real.log k ∧
    ∀ f : ℝ → Fin k, Measurable f →
      (InformationTheory.mutualInfoRV W (f ∘ W) P).toReal = Real.log k →
      mmse P W (f_star ∘ W) ≤ mmse P W (f ∘ W) := by
  have hp_pos : ∀ i : Fin k, 0 < ((PMF.uniformFintype (Fin k)) i).toReal := by
    intro i
    simp [PMF.uniformFintype_apply, ENNReal.toReal_inv, Nat.cast_pos.mpr (NeZero.pos k)]
  have hid_L2 : MemLp id 2 (P.map W) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW_meas.aemeasurable).mpr hW_L2
  obtain ⟨σ_star, _, _, _, hf_min⟩ :=
    exists_optimal_perm_and_quantizer (P.map W) hid_L2 (PMF.uniformFintype (Fin k)) hp_pos
  have hf_meas : Measurable (optimalQuantizer (P.map W) (PMF.uniformFintype (Fin k)) σ) :=
    measurable_optimalQuantizer (P.map W) (PMF.uniformFintype (Fin k)) σ
  have hf_law : P.map (optimalQuantizer (P.map W) (PMF.uniformFintype (Fin k)) σ ∘ W) =
      (PMF.uniformFintype (Fin k)).toMeasure := by
    rw [← Measure.map_map hf_meas hW_meas,
      map_optimalQuantizer_eq (P.map W) (PMF.uniformFintype (Fin k)) σ]
  have hlaw_eq : ∀ g : ℝ → Fin k, Measurable g → mmse P W (g ∘ W) = lawMmse (P.map W) g := by
    intro g hg
    rw [lawMmse_def, mmse_def, mmse_def]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, id_eq]
    refine exists_congr fun h ↦ ?_
    have hh_meas : StronglyMeasurable fun x : ℝ ↦ (x - h (g x)) ^ 2 :=
      ((measurable_id.sub ((measurable_of_countable h).comp hg)).pow_const 2).stronglyMeasurable
    rw [integral_map hW_meas.aemeasurable hh_meas.aestronglyMeasurable]
    rfl
  refine ⟨hf_meas, uniformFintype_quantizer_maximizes_mutualInfoRV P hW_meas hf_meas hf_law, ?_⟩
  intro f hf hmi
  have hprob : IsProbabilityMeasure (P.map (f ∘ W)) :=
    ⟨by simp [Measure.map_apply (hf.comp hW_meas) MeasurableSet.univ]⟩
  have hent : InformationTheory.shannonEntropyReal (P.map (f ∘ W)) =
      Real.log (Fintype.card (Fin k)) := by
    rw [← InformationTheory.shannonEntropyRVReal_def,
      ← deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal P hW_meas hf,
      Fintype.card_fin]
    exact hmi
  have hsing := (InformationTheory.shannonEntropyReal_eq_log_card_iff (P.map (f ∘ W))).mp hent
  have hmap_unif : P.map (f ∘ W) = (PMF.uniformFintype (Fin k)).toMeasure := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [hsing i, PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
      PMF.uniformFintype_apply]
  have hpart_inv := uniformFintype_partitionObjective_perm_invariant (P.map W) σ σ_star
  have hmmse_inv :
      lawMmse (P.map W) (optimalQuantizer (P.map W) (PMF.uniformFintype (Fin k)) σ) =
        lawMmse (P.map W) (optimalQuantizer (P.map W) (PMF.uniformFintype (Fin k)) σ_star) := by
    rw [lawMmse_optimalQuantizer_eq, lawMmse_optimalQuantizer_eq,
      lawMmse_eq_secondMoment_sub (P.map W) hid_L2
        (measurable_quantizerOfPartition (P.map W)
          (isAdmissiblePartition_contiguousPartition (PMF.uniformFintype (Fin k)) σ)),
      lawMmse_eq_secondMoment_sub (P.map W) hid_L2
        (measurable_quantizerOfPartition (P.map W)
          (isAdmissiblePartition_contiguousPartition (PMF.uniformFintype (Fin k)) σ_star)),
      lawCondMeanSq_quantizerOfPartition_eq (P.map W)
        (isAdmissiblePartition_contiguousPartition (PMF.uniformFintype (Fin k)) σ),
      lawCondMeanSq_quantizerOfPartition_eq (P.map W)
        (isAdmissiblePartition_contiguousPartition (PMF.uniformFintype (Fin k)) σ_star),
      hpart_inv]
  rw [hlaw_eq _ hf_meas, hmmse_inv, hlaw_eq f hf]
  apply hf_min f hf
  rw [Measure.map_map hf hW_meas, hmap_unif]

end UniformOutput

/-! ### Section IV.D: Explicit control of output entropy -/

section EntropyControl

/-- When a quantizer `f : ℝ → Fin k` induces target output distribution `p : PMF (Fin k)`, the
output Shannon entropy equals $H(p)$. -/
theorem quantizer_shannonEntropyRVReal_eq_pmfShannonEntropyReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : Ω → ℝ} {k : ℕ} {f : ℝ → Fin k} {p : PMF (Fin k)}
    (hlaw : P.map (f ∘ W) = p.toMeasure) :
    InformationTheory.shannonEntropyRVReal (f ∘ W) P =
      InformationTheory.pmfShannonEntropyReal p := by
  rw [InformationTheory.shannonEntropyRVReal_def, hlaw,
    InformationTheory.shannonEntropyReal_toMeasure]

/-- Under prescribed output distribution `p : PMF (Fin k)`, the quantizer output entropy is at
most $\log k$. -/
theorem quantizer_shannonEntropyRVReal_le_log {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : Ω → ℝ} {k : ℕ} {f : ℝ → Fin k} {p : PMF (Fin k)}
    (hlaw : P.map (f ∘ W) = p.toMeasure) :
    InformationTheory.shannonEntropyRVReal (f ∘ W) P ≤ Real.log k := by
  rw [quantizer_shannonEntropyRVReal_eq_pmfShannonEntropyReal P hlaw]
  simpa only [Fintype.card_fin] using InformationTheory.pmfShannonEntropyReal_le_log_card p

/-- Under prescribed output distribution `p : PMF (Fin k)` (`k ≥ 1`), the quantizer output entropy
attains $\log k$ if and only if $p$ is uniform on `Fin k`. -/
theorem quantizer_shannonEntropyRVReal_eq_log_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : Ω → ℝ} {k : ℕ} [NeZero k] {f : ℝ → Fin k} {p : PMF (Fin k)}
    (hlaw : P.map (f ∘ W) = p.toMeasure) :
    InformationTheory.shannonEntropyRVReal (f ∘ W) P = Real.log k ↔
      p = PMF.uniformFintype (Fin k) := by
  rw [quantizer_shannonEntropyRVReal_eq_pmfShannonEntropyReal P hlaw]
  simpa only [Fintype.card_fin] using InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p

end EntropyControl

end Papers.arxiv_2606_10458
