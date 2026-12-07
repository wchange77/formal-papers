module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Berlin, "Full-range Binary
   Classifier Calibration for Stable Model Updates in Production", arXiv:2607.05481,
   https://arxiv.org/abs/2607.05481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Sampling Variance, Binomial Planning Rule, and Score-Granularity Floor

This module formalizes Section 2.1 (`sec:precision`), Appendix A.1
(`sec:sample-size-rule-derivation`), Table 1 (`tab:sample-sizes`), and the
score-granularity floor in Section 7 (`sec:limitations`) of Konstantin Berlin,
*Full-range Binary Classifier Calibration for Stable Model Updates in Production*
(`arXiv:2607.05481`).

## Main definitions

* `Papers.arxiv_2607_05481.empiricalFPR`: empirical false-positive rate
  `\widehat{q}(\tau) = (1 / n) \sum_{i=1}^n \mathbf{1}\{S_i \ge \tau\}`
  (`eq:fixed-threshold-binomial`).
* `Papers.arxiv_2607_05481.survivalFPR`: fresh-sample benign false-positive rate
  `q(\tau) = \mathbb{P}(S_{\mathrm{benign}} \ge \tau)` (`eq:true-deployment-fpr`).
* `Papers.arxiv_2607_05481.normalHalfWidth`: normal-approximation 95% interval half-width
  `2 \sqrt{p(1 - p) / n}` (`eq:normal-binomial-interval`, `eq:appendix-absolute-half-width`).
* `Papers.arxiv_2607_05481.tailHalfWidth`: low-FPR half-width bound `2 \sqrt{p / n}`
  (`eq:appendix-tail-half-width`).
* `Papers.arxiv_2607_05481.sampleSizeRule`: sample-size planning formula `4 / (r^2 p)`
  (`eq:relative-sample-size-rule`, `eq:appendix-sample-size-solve`).

## Main results

* `Papers.arxiv_2607_05481.hasLaw_firingCount_binomial`: the benign firing count at a fixed
  threshold has exact law `\mathrm{Bin}(n, q(\tau))`.
* `Papers.arxiv_2607_05481.integral_empiricalFPR_eq_survivalFPR` and
  `Papers.arxiv_2607_05481.variance_empiricalFPR_eq`: exact mean `q(\tau)` and exact variance
  `q(\tau)(1 - q(\tau)) / n` of `\widehat{q}(\tau)` for i.i.d. benign calibration scores.
* `Papers.arxiv_2607_05481.tailHalfWidth_eq_iff_eq_sampleSizeRule` and
  `Papers.arxiv_2607_05481.normalHalfWidth_le_of_sampleSizeRule_le`: exact derivation and
  conservative guarantee of the sample-size rule `n \ge 4 / (r^2 p)`.
* `Papers.arxiv_2607_05481.table_sample_sizes`: exact values for all 18 entries of Table 1
  (`tab:sample-sizes`) and inline examples.
* `Papers.arxiv_2607_05481.score_granularity_floor`: tie-at-maximum FPR gap from Section 7.
-/

public section

namespace Papers.arxiv_2607_05481

open scoped MeasureTheory ProbabilityTheory unitInterval
open MeasureTheory ProbabilityTheory Set

/-- Empirical false-positive rate at a fixed threshold `τ` over `n` benign calibration scores
(`main.tex`, `eq:fixed-threshold-binomial`):
`\widehat{q}(\tau) = (1 / n) \sum_{i=1}^n \mathbf{1}\{S_i \ge \tau\}`. -/
noncomputable def empiricalFPR {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) : ℝ :=
  (∑ i : Fin n, if τ ≤ s i then (1 : ℝ) else 0) / (n : ℝ)

/-- Number of benign calibration samples scoring at or above threshold `τ`. -/
noncomputable def firingCount {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) : ℕ :=
  ∑ i : Fin n, if τ ≤ s i then (1 : ℕ) else 0

/-- Fresh-sample benign false-positive rate (survival probability) at threshold `τ` for benign
score law `μ` (`main.tex`, `eq:true-deployment-fpr`): `q(\tau) = \mu([\tau, \infty))`. -/
noncomputable def survivalFPR (μ : Measure ℝ) (τ : ℝ) : ℝ :=
  μ.real (Ici τ)

/-- Fresh-sample benign false-positive rate packaged in the unit interval `[0, 1]`. -/
noncomputable def survivalFPRUnit (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) : I :=
  ⟨survivalFPR μ τ, measureReal_nonneg, measureReal_le_one⟩

/-- Normal-approximation 95% confidence-interval half-width (`main.tex`,
`eq:normal-binomial-interval` and `eq:appendix-absolute-half-width`):
`2 \sqrt{p(1 - p) / n}`. -/
noncomputable def normalHalfWidth (p n : ℝ) : ℝ :=
  2 * Real.sqrt (p * (1 - p) / n)

/-- Low-FPR regime half-width approximation (`main.tex`, `eq:appendix-tail-half-width`):
`2 \sqrt{p / n}`. -/
noncomputable def tailHalfWidth (p n : ℝ) : ℝ :=
  2 * Real.sqrt (p / n)

/-- Sample-size planning rule (`main.tex`, `eq:relative-sample-size-rule` and
`eq:appendix-sample-size-solve`): `n = 4 / (r^2 p)`. -/
noncomputable def sampleSizeRule (p r : ℝ) : ℝ :=
  4 / (r ^ 2 * p)

/-- `empiricalFPR` equals `firingCount` divided by `n`. -/
theorem empiricalFPR_eq_firingCount_div {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) :
    empiricalFPR s τ = (firingCount s τ : ℝ) / (n : ℝ) := by
  unfold empiricalFPR firingCount
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- `firingCount` equals the cardinality of `{i | τ ≤ s i}`. -/
theorem firingCount_eq_card_filter {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) :
    firingCount s τ = by classical exact (Finset.univ.filter (fun i : Fin n ↦ τ ≤ s i)).card := by
  classical
  unfold firingCount
  simp [Finset.sum_boole]

/-- `empiricalFPR` is nonnegative. -/
theorem empiricalFPR_nonneg {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) :
    0 ≤ empiricalFPR s τ := by
  unfold empiricalFPR
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg n)
  split_ifs <;> norm_num

/-- `empiricalFPR` is at most `1`. -/
theorem empiricalFPR_le_one {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) :
    empiricalFPR s τ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalFPR]
  · unfold empiricalFPR
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ))]
    calc
      (∑ i : Fin n, if τ ≤ s i then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

/-- `empiricalFPR` is antitone (non-increasing) in the score threshold `τ`. -/
theorem empiricalFPR_antitone {n : ℕ} (s : Fin n → ℝ) :
    Antitone (empiricalFPR s) := by
  intro τ₁ τ₂ hτ
  unfold empiricalFPR
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (hτ.trans h₁) h₂
  · norm_num
  · exact le_rfl

/-- `survivalFPR` equals the real measure of the upper ray `[τ, ∞)`. -/
theorem survivalFPR_eq_measureReal_Ici (μ : Measure ℝ) (τ : ℝ) :
    survivalFPR μ τ = μ.real (Ici τ) := by
  unfold survivalFPR
  rfl

/-- `survivalFPR` lies in `[0, 1]` for any probability measure `μ`. -/
theorem survivalFPR_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    survivalFPR μ τ ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `normalHalfWidth` is nonnegative. -/
theorem normalHalfWidth_nonneg (p n : ℝ) : 0 ≤ normalHalfWidth p n := by
  unfold normalHalfWidth
  positivity

/-- Squared form of `normalHalfWidth` for `p ∈ [0, 1]` and `n ≥ 0`. -/
theorem sq_normalHalfWidth {p n : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 ≤ n) :
    normalHalfWidth p n ^ 2 = 4 * (p * (1 - p) / n) := by
  unfold normalHalfWidth
  rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) hn)]
  norm_num

/-- `survivalFPR` is antitone (non-increasing) in the threshold `τ`. -/
theorem survivalFPR_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (survivalFPR μ) := by
  intro τ₁ τ₂ hτ
  exact measureReal_mono (Ici_subset_Ici.mpr hτ)

/-- Exact binomial distribution of the firing count at a fixed score threshold `τ` for `n` i.i.d.
benign scores (`main.tex`, Section 2.1, `eq:fixed-threshold-binomial`). -/
theorem hasLaw_firingCount_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {S : Fin n → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) (τ : ℝ) :
    HasLaw (fun ω ↦ firingCount (fun i ↦ S i ω) τ)
      Bin(n, survivalFPRUnit μ τ) P := by
  have hind : iIndepFun (fun i ω ↦ if τ ≤ S i ω then (1 : ℕ) else 0) P := by
    refine hindep.comp (fun _ x ↦ if τ ≤ x then (1 : ℕ) else 0) fun _ ↦ ?_
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hbern : ∀ i : Fin n,
      HasLaw (fun ω ↦ if τ ≤ S i ω then (1 : ℕ) else 0)
        Ber((1 : ℕ), 0, survivalFPRUnit μ τ) P := by
    intro i
    have hlaw_ind : HasLaw ((Ici τ).indicator (1 : ℝ → ℕ))
        Ber((1 : ℕ), 0, survivalFPRUnit μ τ) μ := by
      simpa [survivalFPRUnit, survivalFPR] using
        hasLaw_indicator_one_bernoulliMeasure (P := μ) (M := ℕ)
          measurableSet_Ici.nullMeasurableSet
    have hcomp := hlaw_ind.comp (hlaw i)
    have hfun : ((Ici τ).indicator (1 : ℝ → ℕ)) ∘ S i =
        fun ω ↦ if τ ≤ S i ω then (1 : ℕ) else 0 := by
      ext ω
      simp [Set.indicator]
    rwa [hfun] at hcomp
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hbern
  simpa [firingCount, Fintype.card_fin] using hsum

/-- Exact expectation of the empirical FPR at a fixed score threshold `τ`:
`\mathbb{E}[\widehat{q}(\tau)] = q(\tau)` (`main.tex`, Section 2.1). -/
theorem integral_empiricalFPR_eq_survivalFPR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≠ 0) {S : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (S i) μ P) (τ : ℝ) :
    ∫ ω, empiricalFPR (fun i ↦ S i ω) τ ∂P = survivalFPR μ τ := by
  let ind : ℝ → ℝ := (Ici τ).indicator (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hind_meas : AEStronglyMeasurable ind μ := hind_int.aestronglyMeasurable
  have hint : ∀ i : Fin n, Integrable (fun ω ↦ if τ ≤ S i ω then (1 : ℝ) else 0) P := by
    intro i
    have hcomp : Integrable (ind ∘ S i) P := (hlaw i).integrable_comp hind_int
    have hfun : ind ∘ S i = fun ω ↦ if τ ≤ S i ω then (1 : ℝ) else 0 := by
      ext ω
      simp [ind, Set.indicator]
    rwa [hfun] at hcomp
  have hterm : ∀ i : Fin n,
      ∫ ω, (if τ ≤ S i ω then (1 : ℝ) else 0) ∂P = survivalFPR μ τ := by
    intro i
    have hcomp : P[ind ∘ S i] = ∫ x, ind x ∂μ := (hlaw i).integral_comp hind_meas
    have hfun : ind ∘ S i = fun ω ↦ if τ ≤ S i ω then (1 : ℝ) else 0 := by
      ext ω
      simp [ind, Set.indicator]
    rw [hfun] at hcomp
    rw [hcomp, integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one]
    rfl
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    ∫ ω, empiricalFPR (fun i ↦ S i ω) τ ∂P
        = ∫ ω, (∑ i : Fin n, if τ ≤ S i ω then (1 : ℝ) else 0) / (n : ℝ) ∂P := rfl
    _ = (∫ ω, ∑ i : Fin n, if τ ≤ S i ω then (1 : ℝ) else 0 ∂P) / (n : ℝ) :=
          integral_div (n : ℝ) _
    _ = (∑ i : Fin n, ∫ ω, (if τ ≤ S i ω then (1 : ℝ) else 0) ∂P) / (n : ℝ) := by
          rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
    _ = (∑ _i : Fin n, survivalFPR μ τ) / (n : ℝ) := by
          simp_rw [hterm]
    _ = survivalFPR μ τ := by
          simp [hne]

/-- Exact variance of the empirical FPR at a fixed score threshold `τ`:
`\mathrm{Var}(\widehat{q}(\tau)) = q(\tau)(1 - q(\tau)) / n`
(`main.tex`, Section 2.1, `eq:normal-binomial-interval`). -/
theorem variance_empiricalFPR_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≠ 0) {S : Fin n → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) (τ : ℝ) :
    Var[fun ω ↦ empiricalFPR (fun i ↦ S i ω) τ; P] =
      survivalFPR μ τ * (1 - survivalFPR μ τ) / (n : ℝ) := by
  have hbin := hasLaw_firingCount_binomial hindep hlaw τ
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, survivalFPRUnit μ τ)
      Bin(n, survivalFPRUnit μ τ) :=
    hasLaw_map measurable_from_top.aemeasurable
  have hcount : HasLaw (fun ω ↦ (firingCount (fun i ↦ S i ω) τ : ℝ))
      Bin(ℝ, n, survivalFPRUnit μ τ) P := hcast.comp hbin
  have hvar_count : Var[fun ω ↦ (firingCount (fun i ↦ S i ω) τ : ℝ); P] =
      survivalFPR μ τ * (1 - survivalFPR μ τ) * (n : ℝ) := by
    simpa [survivalFPRUnit] using TauCeti.Probability.variance_of_hasLaw_binomial hcount
  have heq : (fun ω ↦ empiricalFPR (fun i ↦ S i ω) τ) =
      fun ω ↦ (n : ℝ)⁻¹ * (firingCount (fun i ↦ S i ω) τ : ℝ) := by
    ext ω
    rw [empiricalFPR_eq_firingCount_div, div_eq_inv_mul]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [heq, variance_const_mul (n : ℝ)⁻¹ _ P, hvar_count]
  field_simp [hne]

/-- The exact normal-approximation half-width is bounded above by the low-FPR tail half-width
(`main.tex`, Appendix A.1, `eq:appendix-absolute-half-width` and
`eq:appendix-tail-half-width`). -/
theorem normalHalfWidth_le_tailHalfWidth {p n : ℝ} (hp0 : 0 ≤ p) (hn : 0 ≤ n) :
    normalHalfWidth p n ≤ tailHalfWidth p n := by
  unfold normalHalfWidth tailHalfWidth
  have h1 : p * (1 - p) ≤ p := by nlinarith
  have h2 : p * (1 - p) / n ≤ p / n := div_le_div_of_nonneg_right h1 hn
  gcongr

/-- Exact algebraic equivalence deriving the sample-size planning rule from the low-FPR relative
half-width equation (`main.tex`, Appendix A.1, `eq:appendix-sample-size-solve`):
`2 \sqrt{p / n} = r p \iff n = 4 / (r^2 p)`. -/
theorem tailHalfWidth_eq_iff_eq_sampleSizeRule {p r n : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hn : 0 < n) :
    tailHalfWidth p n = r * p ↔ n = sampleSizeRule p r := by
  unfold tailHalfWidth sampleSizeRule
  have hpn : 0 ≤ p / n := div_nonneg hp.le hn.le
  constructor
  · intro h
    have hsq : (2 * Real.sqrt (p / n)) ^ 2 = (r * p) ^ 2 := by rw [h]
    rw [mul_pow, Real.sq_sqrt hpn] at hsq
    field_simp [hn.ne', hr.ne', hp.ne'] at hsq ⊢
    nlinarith
  · intro h
    have hsq : (2 * Real.sqrt (p / n)) ^ 2 = (r * p) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpn, h]
      field_simp [hr.ne', hp.ne']
      norm_num
    have hnonneg : 0 ≤ 2 * Real.sqrt (p / n) := by positivity
    have hrp : 0 < r * p := mul_pos hr hp
    nlinarith

/-- Inequality form of the sample-size planning rule:
`2 \sqrt{p / n} \le r p \iff 4 / (r^2 p) \le n`. -/
theorem tailHalfWidth_le_iff_sampleSizeRule_le {p r n : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hn : 0 < n) :
    tailHalfWidth p n ≤ r * p ↔ sampleSizeRule p r ≤ n := by
  unfold tailHalfWidth sampleSizeRule
  have hrp : 0 < r * p := mul_pos hr hp
  have hpn : 0 ≤ p / n := div_nonneg hp.le hn.le
  have h2nonneg : 0 ≤ 2 * Real.sqrt (p / n) := by positivity
  rw [← sq_le_sq₀ h2nonneg hrp.le, mul_pow, Real.sq_sqrt hpn]
  have htwo : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [htwo, ← mul_div_assoc, div_le_iff₀ hn, div_le_iff₀ (by positivity : 0 < r ^ 2 * p)]
  constructor <;> intro h <;> nlinarith

/-- Conservative guarantee of the planning rule: whenever `n \ge 4 / (r^2 p)` with `p > 0`,
the full normal-approximation 95% interval half-width satisfies
`2 \sqrt{p(1 - p) / n} \le r p` (`main.tex`, `eq:normal-binomial-interval` and
`eq:relative-sample-size-rule`). -/
theorem normalHalfWidth_le_of_sampleSizeRule_le {p r n : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hn : sampleSizeRule p r ≤ n) :
    normalHalfWidth p n ≤ r * p := by
  have hpos : 0 < sampleSizeRule p r := by
    unfold sampleSizeRule
    positivity
  have hn_pos : 0 < n := lt_of_lt_of_le hpos hn
  exact (normalHalfWidth_le_tailHalfWidth hp.le hn_pos.le).trans
    ((tailHalfWidth_le_iff_sampleSizeRule_le hp hr hn_pos).mpr hn)

/-- Exact verification of all 18 entries in Table 1 (`main.tex`, `tab:sample-sizes`) together with
the inline 0.1% FPR planning examples (`main.tex`, Section 2.1 and Appendix A.1). -/
theorem table_sample_sizes :
    sampleSizeRule (10 ^ (-1 : ℤ)) 0.5 = 160 ∧
    sampleSizeRule (10 ^ (-1 : ℤ)) 0.25 = 640 ∧
    sampleSizeRule (10 ^ (-1 : ℤ)) 0.1 = 4000 ∧
    sampleSizeRule (10 ^ (-2 : ℤ)) 0.5 = 1600 ∧
    sampleSizeRule (10 ^ (-2 : ℤ)) 0.25 = 6400 ∧
    sampleSizeRule (10 ^ (-2 : ℤ)) 0.1 = 40000 ∧
    sampleSizeRule (10 ^ (-3 : ℤ)) 0.5 = 16000 ∧
    sampleSizeRule (10 ^ (-3 : ℤ)) 0.25 = 64000 ∧
    sampleSizeRule (10 ^ (-3 : ℤ)) 0.1 = 400000 ∧
    sampleSizeRule (10 ^ (-4 : ℤ)) 0.5 = 160000 ∧
    sampleSizeRule (10 ^ (-4 : ℤ)) 0.25 = 640000 ∧
    sampleSizeRule (10 ^ (-4 : ℤ)) 0.1 = 4000000 ∧
    sampleSizeRule (10 ^ (-5 : ℤ)) 0.5 = 1600000 ∧
    sampleSizeRule (10 ^ (-5 : ℤ)) 0.25 = 6400000 ∧
    sampleSizeRule (10 ^ (-5 : ℤ)) 0.1 = 40000000 ∧
    sampleSizeRule (10 ^ (-6 : ℤ)) 0.5 = 16000000 ∧
    sampleSizeRule (10 ^ (-6 : ℤ)) 0.25 = 64000000 ∧
    sampleSizeRule (10 ^ (-6 : ℤ)) 0.1 = 400000000 ∧
    (0.001 : ℝ) * (1 - 0.25) = 0.00075 ∧
    (0.001 : ℝ) * (1 + 0.25) = 0.00125 := by
  unfold sampleSizeRule
  norm_num

/-- Score-granularity floor (`main.tex`, Section 7, `sec:limitations`):
if `m` of `n` benign calibration samples attain the maximum score `sMax`, then no threshold `τ`
can produce an empirical FPR strictly between `0` and `m / n`. -/
theorem score_granularity_floor {n m : ℕ} (s : Fin n → ℝ) (sMax : ℝ)
    (hle : ∀ i, s i ≤ sMax)
    (hmax : m ≤ firingCount s sMax) (τ : ℝ) :
    empiricalFPR s τ = 0 ∨ (m : ℝ) / (n : ℝ) ≤ empiricalFPR s τ := by
  rcases le_or_gt τ sMax with hτ | hτ
  · right
    have hmono : empiricalFPR s sMax ≤ empiricalFPR s τ := empiricalFPR_antitone s hτ
    have hbound : (m : ℝ) / (n : ℝ) ≤ empiricalFPR s sMax := by
      rw [empiricalFPR_eq_firingCount_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmax) (Nat.cast_nonneg n)
    exact hbound.trans hmono
  · left
    unfold empiricalFPR
    have hzero : ∀ i : Fin n, ¬ (τ ≤ s i) := fun i hle' ↦
      not_lt_of_ge (hle'.trans (hle i)) hτ
    simp [hzero]

/-- Numeric check for the Section 7 score-granularity jump: `24 / 59706 ≈ 0.0402%`. -/
theorem score_granularity_floor_example :
    (0.0004019 : ℝ) < (24 : ℝ) / 59706 ∧ (24 : ℝ) / 59706 < 0.0004020 := by
  norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for the binomial sampling variance
results, instantiated on 10 i.i.d. `Uniform(0, 1)` benign scores at threshold `τ = 0.7`. -/
theorem nonvacuity_sampling_variance :
    iIndepFun (fun (i : Fin 10) (ω : Fin 10 → ℝ) ↦ ω i)
      (Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)) ∧
    (∀ i : Fin 10,
      HasLaw (fun ω : Fin 10 → ℝ ↦ ω i) (TauCeti.Probability.uniformMeasure 0 1)
        (Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1))) ∧
    survivalFPR (TauCeti.Probability.uniformMeasure 0 1) 0.7 = 0.3 ∧
    Var[fun ω : Fin 10 → ℝ ↦ empiricalFPR (fun i ↦ ω i) 0.7;
      Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)] =
      0.3 * 0.7 / 10 := by
  have hind : iIndepFun (fun (i : Fin 10) (ω : Fin 10 → ℝ) ↦ ω i)
      (Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 10,
      HasLaw (fun ω : Fin 10 → ℝ ↦ ω i) (TauCeti.Probability.uniformMeasure 0 1)
        (Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)) := fun i ↦
    (measurePreserving_eval (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
  have hsurv : survivalFPR (TauCeti.Probability.uniformMeasure 0 1) 0.7 = 0.3 := by
    rw [survivalFPR, Measure.real_def,
      TauCeti.Probability.uniformMeasure_Ici (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hind, hlaw, hsurv, ?_⟩
  rw [variance_empiricalFPR_eq (by decide) hind hlaw 0.7, hsurv]
  norm_num

end Papers.arxiv_2607_05481
