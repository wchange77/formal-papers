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

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_05481.SamplingVariance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile.Median

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Quantile

/-!
# Edge-of-Sample Bias, Order-Statistic Fresh-Sample FPR, and Filliben Plotting Positions

This module formalizes Section 2.2 (`sec:bias`) and the exact distribution formulas supporting
Appendix A.2 (`sec:plotting-position-simulation`) of Konstantin Berlin,
*Full-range Binary Classifier Calibration for Stable Model Updates in Production*
(`arXiv:2607.05481`).

## Indexing convention

Ranks from the largest benign score downward are indexed by `k : Fin n`, corresponding to
1-based downward rank `r = (k : ℕ) + 1 ∈ {1, ..., n}` (`main.tex`, Section 2.2, line 192).
Thus `k = 0` is the largest benign score (`r = 1`), and `k = Fin.last (n - 1)` is the smallest
benign score (`r = n`), matching `k = n - j + 1` for ascending order statistic `s_(j)`
(`main.tex`, Section 3, line 279).

## Main definitions

* `Papers.arxiv_2607_05481.rankThreshold`: `k`-th largest benign score `\tau_k`, defined via
  `TauCeti.orderStatistic (Fin.rev k)`.
* `Papers.arxiv_2607_05481.rankFreshFPR`: fresh-sample FPR `q_k = q(\tau_k)` at the
  rank-selected threshold (`eq:rank-selected-fpr`).
* `Papers.arxiv_2607_05481.samplePlottingPos`: naive in-sample label `k / n`
  (`eq:uncorrected-rank-position`).
* `Papers.arxiv_2607_05481.meanPlottingPos`: mean-corrected label `k / (n + 1)`
  (`eq:mean-rank-position`).
* `Papers.arxiv_2607_05481.fillibenPlottingPos`: Filliben median plotting-position label
  with exact endpoint values `1 - 0.5^{1/n}` and `0.5^{1/n}` and interior approximation
  `(k - 0.3175) / (n + 0.365)` (`eq:filliben-position`).

## Main results

* `Papers.arxiv_2607_05481.hasLaw_rankFreshFPR_beta`: for any continuous (atomless) benign
  distribution `μ` and i.i.d. benign scores, `q_k` has exact law `\mathrm{Beta}(k, n + 1 - k)`.
* `Papers.arxiv_2607_05481.integral_rankFreshFPR_eq_meanPlottingPos`: exact expectation
  `\mathbb{E}[q_k] = k / (n + 1)` (`eq:mean-rank-position`).
* `Papers.arxiv_2607_05481.isMedian_rankFreshFPR_largest` and
  `Papers.arxiv_2607_05481.isMedian_rankFreshFPR_smallest`: exact endpoint medians
  `1 - 0.5^{1/n}` and `0.5^{1/n}` matching Filliben's endpoint rules.
* `Papers.arxiv_2607_05481.fillibenPlottingPos_strictMono`,
  `Papers.arxiv_2607_05481.fillibenPlottingPos_symm`,
  `Papers.arxiv_2607_05481.meanPlottingPos_lt_samplePlottingPos`, and
  `Papers.arxiv_2607_05481.fillibenPlottingPos_lt_meanPlottingPos`: ordering, reflection
  symmetry, and bias inequalities for plotting-position rules.
-/

public section

namespace Papers.arxiv_2607_05481

open scoped MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

/-- The `((k : ℕ) + 1)`-th largest benign score `\tau_k` among `n` scores `s : Fin n → ℝ`
(`main.tex`, Section 2.2, line 192; Section 3, line 279). -/
noncomputable def rankThreshold {n : ℕ} (k : Fin n) (s : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic (Fin.rev k) s

/-- Fresh-sample benign FPR `q_k = q(\tau_k)` at the rank-selected threshold `\tau_k`
(`main.tex`, `eq:rank-selected-fpr`). -/
noncomputable def rankFreshFPR (μ : Measure ℝ) {n : ℕ} (k : Fin n) (s : Fin n → ℝ) : ℝ :=
  survivalFPR μ (rankThreshold k s)

/-- Naive in-sample rank plotting position `\widetilde{q}_k^{\mathrm{sample}} = k / n` for
1-based downward rank `(k : ℕ) + 1` (`main.tex`, `eq:uncorrected-rank-position`). -/
noncomputable def samplePlottingPos {n : ℕ} (k : Fin n) : ℝ :=
  ((k : ℕ) + 1 : ℝ) / (n : ℝ)

/-- Mean-corrected rank plotting position `\widetilde{q}_k^{\mathrm{mean}} = k / (n + 1)` for
1-based downward rank `(k : ℕ) + 1` (`main.tex`, `eq:mean-rank-position`). -/
noncomputable def meanPlottingPos {n : ℕ} (k : Fin n) : ℝ :=
  ((k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)

/-- Filliben median plotting-position FPR label for 1-based downward rank `(k : ℕ) + 1` out of `n`
benign samples (`main.tex`, `eq:filliben-position` and line 222):
`1 - 0.5^{1/n}` at the largest score (`k = 0`), `0.5^{1/n}` at the smallest score
(`(k : ℕ) + 1 = n`), and `((k + 1) - 0.3175) / (n + 0.365)` at interior ranks. -/
noncomputable def fillibenPlottingPos {n : ℕ} (k : Fin n) : ℝ :=
  if (k : ℕ) = 0 then 1 - (0.5 : ℝ) ^ ((n : ℝ)⁻¹)
  else if (k : ℕ) + 1 = n then (0.5 : ℝ) ^ ((n : ℝ)⁻¹)
  else (((k : ℕ) + 1 : ℝ) - 0.3175) / ((n : ℝ) + 0.365)

/-- `rankFreshFPR` evaluates `survivalFPR` at `rankThreshold`. -/
theorem rankFreshFPR_eq_survivalFPR (μ : Measure ℝ) {n : ℕ} (k : Fin n) (s : Fin n → ℝ) :
    rankFreshFPR μ k s = survivalFPR μ (rankThreshold k s) := by
  unfold rankFreshFPR
  rfl

/-- Explicit fraction formula for `samplePlottingPos`: `((k : ℕ) + 1) / n`. -/
theorem samplePlottingPos_eq {n : ℕ} (k : Fin n) :
    samplePlottingPos k = ((k : ℕ) + 1 : ℝ) / (n : ℝ) := by
  unfold samplePlottingPos
  rfl

/-- Explicit fraction formula for `meanPlottingPos`: `((k : ℕ) + 1) / (n + 1)`. -/
theorem meanPlottingPos_eq {n : ℕ} (k : Fin n) :
    meanPlottingPos k = ((k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) := by
  unfold meanPlottingPos
  rfl

/-- `rankThreshold` is antitone in the downward rank `k`: larger downward rank gives a lower or
equal score threshold. -/
theorem rankThreshold_antitone {n : ℕ} (s : Fin n → ℝ) :
    Antitone (fun k : Fin n ↦ rankThreshold k s) := by
  intro k₁ k₂ hk
  dsimp only [rankThreshold]
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort s (Fin.rev_le_rev.mpr hk)

/-- The 1st largest benign score (`k = 0`) equals the sample maximum. -/
theorem rankThreshold_zero {m : ℕ} (s : Fin (m + 1) → ℝ) :
    rankThreshold (0 : Fin (m + 1)) s = Finset.univ.sup' Finset.univ_nonempty s := by
  unfold rankThreshold
  rw [Fin.rev_zero, TauCeti.orderStatistic_last]

/-- The `n`-th largest benign score (`k = Fin.last m`) equals the sample minimum. -/
theorem rankThreshold_last {m : ℕ} (s : Fin (m + 1) → ℝ) :
    rankThreshold (Fin.last m) s = Finset.univ.inf' Finset.univ_nonempty s := by
  unfold rankThreshold
  rw [Fin.rev_last, TauCeti.orderStatistic_zero]

/-- `rankThreshold` commutes with any monotone rescaling `f : ℝ → ℝ`. -/
theorem rankThreshold_comp_of_monotone {n : ℕ} {f : ℝ → ℝ} (hf : Monotone f)
    (k : Fin n) (s : Fin n → ℝ) :
    rankThreshold k (f ∘ s) = f (rankThreshold k s) :=
  TauCeti.orderStatistic_comp_of_monotone f hf (Fin.rev k) s

/-- `rankThreshold` lies in `[a, b]` whenever every score lies in `[a, b]`. -/
theorem rankThreshold_mem_Icc {n : ℕ} (k : Fin n) {s : Fin n → ℝ} {a b : ℝ}
    (hs : ∀ i, s i ∈ Icc a b) :
    rankThreshold k s ∈ Icc a b := by
  unfold rankThreshold
  rw [TauCeti.orderStatistic_def]
  exact hs (Tuple.sort s (Fin.rev k))

/-- `rankFreshFPR` is monotone (non-decreasing) in the downward rank `k`. -/
theorem rankFreshFPR_monotone (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (s : Fin n → ℝ) :
    Monotone (fun k : Fin n ↦ rankFreshFPR μ k s) := fun _ _ hk ↦
  survivalFPR_antitone μ (rankThreshold_antitone s hk)

/-- For any continuous (atomless) probability distribution `μ` on `ℝ`, the survival FPR satisfies
`q(\tau) = 1 - \mathrm{cdf}_\mu(\tau)`. -/
theorem survivalFPR_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (τ : ℝ) :
    survivalFPR μ τ = 1 - cdf μ τ := by
  rw [survivalFPR_eq_measureReal_Ici, cdf_eq_real]
  have hcompl : μ.real (Iic τ) + μ.real (Ioi τ) = 1 := by
    have hunion : Iic τ ∪ Ioi τ = Set.univ := Iic_union_Ioi
    have hdisj : Disjoint (Iic τ) (Ioi τ) := Iic_disjoint_Ioi le_rfl
    rw [← measureReal_union hdisj measurableSet_Ioi, hunion, probReal_univ]
  have hIci : μ.real (Ici τ) = μ.real (Ioi τ) := by
    have hEq : Ici τ = {τ} ∪ Ioi τ := by
      ext x
      simp [le_iff_eq_or_lt]
    have hdisj : Disjoint ({τ} : Set ℝ) (Ioi τ) := by
      rw [Set.disjoint_singleton_left]
      exact lt_irrefl τ
    rw [hEq, measureReal_union hdisj measurableSet_Ioi,
      Measure.real_def, measure_singleton, ENNReal.toReal_zero, zero_add]
  linarith

/-- For the standard `Uniform(0, 1)` benign distribution, the survival function is
`q(\tau) = 1 - \tau` on `[0, 1]` (`main.tex`, Appendix A.2, `fig:plotting-position-error`,
lines 536–537). -/
theorem survivalFPR_uniformMeasure_zero_one {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    survivalFPR (TauCeti.Probability.uniformMeasure 0 1) τ = 1 - τ := by
  rw [survivalFPR_eq_measureReal_Ici, Measure.real_def,
    TauCeti.Probability.uniformMeasure_Ici (by norm_num) h0]
  have hsub : 0 ≤ 1 - τ := by linarith
  simp [ENNReal.toReal_ofReal hsub]

/-- At the `k`-th largest benign score `\tau_k`, at least `k` of the `n` calibration scores are
at or above `\tau_k`, so `\widehat{q}(\tau_k) \ge k / n` (`main.tex`, Section 2.2, line 204). -/
theorem samplePlottingPos_le_empiricalFPR_rankThreshold {n : ℕ} (k : Fin n) (s : Fin n → ℝ) :
    samplePlottingPos k ≤ empiricalFPR s (rankThreshold k s) := by
  classical
  rw [empiricalFPR_eq_firingCount_div, firingCount_eq_card_filter, samplePlottingPos]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hnotlt : ¬ (TauCeti.orderStatistic (Fin.rev k) s < TauCeti.orderStatistic (Fin.rev k) s) :=
    lt_irrefl _
  rw [TauCeti.orderStatistic_lt_iff] at hnotlt
  have hcard_lt : (Finset.univ.filter (fun i : Fin n ↦ s i < rankThreshold k s)).card ≤
      (Fin.rev k : ℕ) := Nat.not_lt.mp hnotlt
  have hcompl :
      (Finset.univ.filter (fun i : Fin n ↦ s i < rankThreshold k s)).card +
      (Finset.univ.filter (fun i : Fin n ↦ rankThreshold k s ≤ s i)).card = n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ s i < rankThreshold k s)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  have hrev : (Fin.rev k : ℕ) = n - ((k : ℕ) + 1) := Fin.val_rev k
  have hge : (k : ℕ) + 1 ≤
      (Finset.univ.filter (fun i : Fin n ↦ rankThreshold k s ≤ s i)).card := by
    omega
  exact_mod_cast hge

/-- When all `n` benign calibration scores are pairwise distinct, exactly `k` scores are at or above
the `k`-th largest threshold `\tau_k`, so `\widehat{q}(\tau_k) = k / n`
(`main.tex`, `eq:uncorrected-rank-position`, line 204). -/
theorem empiricalFPR_rankThreshold_eq_samplePlottingPos {n : ℕ} (k : Fin n) {s : Fin n → ℝ}
    (hinj : Function.Injective s) :
    empiricalFPR s (rankThreshold k s) = samplePlottingPos k := by
  classical
  apply le_antisymm _ (samplePlottingPos_le_empiricalFPR_rankThreshold k s)
  rw [empiricalFPR_eq_firingCount_div, firingCount_eq_card_filter, samplePlottingPos]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hle : TauCeti.orderStatistic (Fin.rev k) s ≤ TauCeti.orderStatistic (Fin.rev k) s := le_rfl
  rw [TauCeti.orderStatistic_le_iff] at hle
  have hcard_le : (Fin.rev k : ℕ) <
      (Finset.univ.filter (fun i : Fin n ↦ s i ≤ rankThreshold k s)).card := hle
  have hsplit :
      (Finset.univ.filter (fun i : Fin n ↦ s i ≤ rankThreshold k s)).card =
      (Finset.univ.filter (fun i : Fin n ↦ s i < rankThreshold k s)).card +
      (Finset.univ.filter (fun i : Fin n ↦ s i = rankThreshold k s)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp [le_iff_lt_or_eq]
    · rw [Finset.disjoint_filter]
      intro i _ hlt heq
      exact ne_of_lt hlt heq
  have heq_card : (Finset.univ.filter (fun i : Fin n ↦ s i = rankThreshold k s)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hinj (hi.trans hj.symm)
  have hcompl :
      (Finset.univ.filter (fun i : Fin n ↦ s i < rankThreshold k s)).card +
      (Finset.univ.filter (fun i : Fin n ↦ rankThreshold k s ≤ s i)).card = n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ s i < rankThreshold k s)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  have hrev : (Fin.rev k : ℕ) = n - ((k : ℕ) + 1) := Fin.val_rev k
  have hle_count : (Finset.univ.filter (fun i : Fin n ↦ rankThreshold k s ≤ s i)).card ≤
      (k : ℕ) + 1 := by
    omega
  exact_mod_cast hle_count

/-- Exact Beta distribution of the fresh-sample FPR `q_k = q(\tau_k)` at the `k`-th largest
benign score: for any continuous (atomless) benign score distribution `μ` and `n` i.i.d. benign
calibration scores, `q_k` has exact law `\mathrm{Beta}(k, n + 1 - k)` (where `k` is the 1-based
downward rank `(k : ℕ) + 1`). -/
theorem hasLaw_rankFreshFPR_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} {S : Fin n → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) (k : Fin n) :
    HasLaw (fun ω ↦ rankFreshFPR μ k (fun i ↦ S i ω))
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) P := by
  have hord := TauCeti.Probability.hasLaw_orderStatistic_iid_map_betaMeasure_quantile
    hindep hlaw (Fin.rev k)
  have ha : ((Fin.rev k : ℕ) : ℝ) + 1 = (n : ℝ) - (k : ℝ) := by
    have hk : (k : ℕ) + 1 ≤ n := k.isLt
    rw [Fin.val_rev, Nat.cast_sub hk]
    push_cast
    ring
  have hb : (n : ℝ) - ((Fin.rev k : ℕ) : ℝ) = (k : ℝ) + 1 := by
    have hk : (k : ℕ) + 1 ≤ n := k.isLt
    rw [Fin.val_rev, Nat.cast_sub hk]
    push_cast
    ring
  rw [ha, hb] at hord
  have hsurv_meas : Measurable (survivalFPR μ) := by
    have hEq : survivalFPR μ = fun x ↦ 1 - cdf μ x := funext (survivalFPR_eq_one_sub_cdf μ)
    rw [hEq]
    exact (Measure.continuous_cdf_of_noAtoms μ).measurable.const_sub 1
  have hcomp_law : HasLaw (survivalFPR μ ∘ fun ω ↦ rankThreshold k (fun i ↦ S i ω))
      (((betaMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)).map μ.quantile).map (survivalFPR μ)) P :=
    (hasLaw_map hsurv_meas.aemeasurable).comp hord
  have hmap_eq :
      ((betaMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)).map μ.quantile).map (survivalFPR μ) =
        betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) := by
    rw [Measure.map_map hsurv_meas (Measure.measurable_quantile μ)]
    have hae : survivalFPR μ ∘ μ.quantile =ᵐ[betaMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)]
        (fun u : ℝ ↦ 1 - u) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _] with u hu
      simp only [Function.comp_apply, survivalFPR_eq_one_sub_cdf μ,
        Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2]
    rw [Measure.map_congr hae, TauCeti.Probability.betaMeasure_map_one_sub]
  rw [hmap_eq] at hcomp_law
  exact hcomp_law

/-- Exact mean fresh-sample FPR at the `k`-th largest benign score (`main.tex`,
`eq:mean-rank-position`, lines 207–211 and 414):
for any continuous (atomless) benign score distribution `μ` and `n` i.i.d. benign scores,
`\mathbb{E}[q_k] = k / (n + 1)` (where `k` is the 1-based downward rank `(k : ℕ) + 1`). -/
theorem integral_rankFreshFPR_eq_meanPlottingPos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} {S : Fin n → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) (k : Fin n) :
    ∫ ω, rankFreshFPR μ k (fun i ↦ S i ω) ∂P = meanPlottingPos k := by
  have hbeta := hasLaw_rankFreshFPR_beta hindep hlaw k
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have hk : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
    linarith
  rw [hbeta.integral_eq, TauCeti.Probability.integral_id_betaMeasure ha hb, meanPlottingPos]
  congr 1
  ring

/-- Exact variance of the fresh-sample FPR `q_k = q(\tau_k)` at the `k`-th largest benign score
under any continuous (atomless) benign score distribution `μ`. -/
theorem variance_rankFreshFPR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} {S : Fin n → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) (k : Fin n) :
    Var[fun ω ↦ rankFreshFPR μ k (fun i ↦ S i ω); P] =
      ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
  have hbeta := hasLaw_rankFreshFPR_beta hindep hlaw k
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have hk : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
    linarith
  rw [hbeta.variance_eq, TauCeti.Probability.variance_id_betaMeasure ha hb]
  congr 1
  ring

private theorem isMedian_map_one_sub {ν : Measure ℝ} {m : ℝ} (h : ν.IsMedian m) :
    (ν.map (fun x : ℝ ↦ 1 - x)).IsMedian (1 - m) := by
  rw [Measure.isMedian_iff] at h ⊢
  have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hpre1 : (fun x : ℝ ↦ 1 - x) ⁻¹' Iic (1 - m) = Ici m := by
    ext x
    simp
  have hpre2 : (fun x : ℝ ↦ 1 - x) ⁻¹' Ici (1 - m) = Iic m := by
    ext x
    simp
  rw [Measure.real_def, Measure.real_def,
    Measure.map_apply hmeas measurableSet_Iic, Measure.map_apply hmeas measurableSet_Ici,
    hpre1, hpre2, ← Measure.real_def, ← Measure.real_def]
  exact ⟨h.2, h.1⟩

/-- Exact median of the fresh-sample FPR at the smallest benign score (`k = Fin.last m` in `m + 1`
benign samples): `0.5^{1/(m+1)}` is an exact median of `q_{m+1}`, matching Filliben's lower-tail
endpoint rule (`main.tex`, Section 2.2, line 222). -/
theorem isMedian_rankFreshFPR_smallest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ} {S : Fin (m + 1) → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) :
    (P.map (fun ω ↦ rankFreshFPR μ (Fin.last m) (fun i ↦ S i ω))).IsMedian
      ((0.5 : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) := by
  have hbeta := hasLaw_rankFreshFPR_beta hindep hlaw (Fin.last m)
  rw [hbeta.map_eq]
  have ha_eq : ((Fin.last m : ℕ) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by simp
  have hb_eq : ((m + 1 : ℕ) : ℝ) - ((Fin.last m : ℕ) : ℝ) = 1 := by simp
  rw [ha_eq, hb_eq]
  have ha_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have : IsProbabilityMeasure (betaMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasureBeta ha_pos one_pos
  have hmed := Measure.isMedian_quantile_half (betaMeasure ((m + 1 : ℕ) : ℝ) 1)
  rw [TauCeti.Probability.quantile_betaMeasure_one_right ha_pos (by norm_num)] at hmed
  have hhalf : (2⁻¹ : ℝ) = (0.5 : ℝ) := by norm_num
  rwa [hhalf] at hmed

/-- Exact median of the fresh-sample FPR at the largest benign score (`k = 0` in `m + 1` benign
samples): `1 - 0.5^{1/(m+1)}` is an exact median of `q_1`, matching Filliben's upper-tail endpoint
rule (`main.tex`, Section 2.2, line 222). -/
theorem isMedian_rankFreshFPR_largest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ} {S : Fin (m + 1) → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) :
    (P.map (fun ω ↦ rankFreshFPR μ (0 : Fin (m + 1)) (fun i ↦ S i ω))).IsMedian
      (1 - (0.5 : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) := by
  have hbeta := hasLaw_rankFreshFPR_beta hindep hlaw (0 : Fin (m + 1))
  rw [hbeta.map_eq]
  have ha_eq : (((0 : Fin (m + 1)) : ℕ) : ℝ) + 1 = 1 := by simp
  have hb_eq : ((m + 1 : ℕ) : ℝ) - (((0 : Fin (m + 1)) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
  rw [ha_eq, hb_eq, ← TauCeti.Probability.betaMeasure_map_one_sub ((m + 1 : ℕ) : ℝ) 1]
  have ha_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have : IsProbabilityMeasure (betaMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasureBeta ha_pos one_pos
  have hmed := Measure.isMedian_quantile_half (betaMeasure ((m + 1 : ℕ) : ℝ) 1)
  rw [TauCeti.Probability.quantile_betaMeasure_one_right ha_pos (by norm_num)] at hmed
  have hhalf : (2⁻¹ : ℝ) = (0.5 : ℝ) := by norm_num
  rw [hhalf] at hmed
  exact isMedian_map_one_sub hmed

/-- Exact median at the center rank `m + 1` of an odd-sized sample `n = 2m + 1`: `1/2` is an exact
median of `q_{m+1}` and agrees identically with both Filliben and mean plotting positions. -/
theorem isMedian_rankFreshFPR_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ} {S : Fin (2 * m + 1) → Ω → ℝ}
    (hindep : iIndepFun S P) (hlaw : ∀ i, HasLaw (S i) μ P) :
    (P.map (fun ω ↦ rankFreshFPR μ ⟨m, by omega⟩ (fun i ↦ S i ω))).IsMedian (1 / 2) ∧
    fillibenPlottingPos (⟨m, by omega⟩ : Fin (2 * m + 1)) = 1 / 2 ∧
    meanPlottingPos (⟨m, by omega⟩ : Fin (2 * m + 1)) = 1 / 2 := by
  let k : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hbeta := hasLaw_rankFreshFPR_beta hindep hlaw k
  have ha_eq : ((k : ℕ) : ℝ) + 1 = (m : ℝ) + 1 := by simp [k]
  have hb_eq : ((2 * m + 1 : ℕ) : ℝ) - ((k : ℕ) : ℝ) = (m : ℝ) + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hmed_beta : (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).IsMedian (1 / 2) := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : IsProbabilityMeasure (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)) :=
      isProbabilityMeasureBeta hpos hpos
    rw [Measure.isMedian_iff]
    have hsym : (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Iic (1 / 2)) =
        (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Ici (1 / 2)) := by
      have hrefl := TauCeti.Probability.betaMeasure_map_one_sub ((m : ℝ) + 1) ((m : ℝ) + 1)
      have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
      have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Iic (1 / 2 : ℝ) = Ici (1 / 2 : ℝ) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_Ici]
        constructor <;> intro hx <;> linarith
      conv_lhs => rw [← hrefl]
      rw [Measure.real_def, Measure.map_apply hmeas measurableSet_Iic, hpre, ← Measure.real_def]
    have hsub : (1 : ℝ) ≤ (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Iic (1 / 2)) +
        (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Ici (1 / 2)) := by
      calc
        (1 : ℝ) = (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real Set.univ := probReal_univ.symm
        _ = (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Iic (1 / 2) ∪ Ici (1 / 2)) := by
              rw [Iic_union_Ici]
        _ ≤ (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Iic (1 / 2)) +
              (betaMeasure ((m : ℝ) + 1) ((m : ℝ) + 1)).real (Ici (1 / 2)) :=
              measureReal_union_le _ _
    constructor <;> linarith
  have hmed : (P.map (fun ω ↦ rankFreshFPR μ k (fun i ↦ S i ω))).IsMedian (1 / 2) := by
    rw [hbeta.map_eq, ha_eq, hb_eq]
    exact hmed_beta
  have hfill : fillibenPlottingPos k = 1 / 2 := by
    unfold fillibenPlottingPos
    rcases eq_or_ne m 0 with rfl | hm
    · simp [k]
      norm_num
    · have h1 : (k : ℕ) ≠ 0 := hm
      have h2 : (k : ℕ) + 1 ≠ 2 * m + 1 := by simp [k]; omega
      simp only [h1, ↓reduceIte, h2, k]
      have hden : ((2 * m + 1 : ℕ) : ℝ) + 0.365 ≠ 0 := by positivity
      field_simp [hden]
      push_cast
      ring
  have hmean : meanPlottingPos k = 1 / 2 := by
    unfold meanPlottingPos
    simp only [k]
    have hden : ((2 * m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
    push_cast
    ring
  exact ⟨hmed, hfill, hmean⟩

/-- The naive sample plotting position is strictly larger than the exact mean plotting position
for every rank `k` (`main.tex`, Section 2.2, line 212): `k / (n + 1) < k / n`. -/
theorem meanPlottingPos_lt_samplePlottingPos {n : ℕ} (k : Fin n) :
    meanPlottingPos k < samplePlottingPos k := by
  unfold meanPlottingPos samplePlottingPos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos k).ne')
  have hk_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
  exact div_lt_div_of_pos_left hk_pos hn_pos (by linarith)

/-- Exact reflection symmetry of Filliben's plotting positions:
`\widetilde{q}_{n + 1 - k}^{\mathrm{Filliben}} = 1 - \widetilde{q}_k^{\mathrm{Filliben}}`. -/
theorem fillibenPlottingPos_symm {n : ℕ} (k : Fin n) :
    fillibenPlottingPos (Fin.rev k) = 1 - fillibenPlottingPos k := by
  unfold fillibenPlottingPos
  have hrev : (Fin.rev k : ℕ) = n - 1 - (k : ℕ) := by rw [Fin.val_rev]; omega
  by_cases hk0 : (k : ℕ) = 0
  · by_cases hn1 : n = 1
    · subst hn1
      have h0 : (Fin.rev k : ℕ) = 0 := by omega
      simp only [hk0, h0, ↓reduceIte]
      norm_num
    · have hrev0 : (Fin.rev k : ℕ) ≠ 0 := by omega
      have hrevn : (Fin.rev k : ℕ) + 1 = n := by omega
      simp only [hk0, hrev0, hrevn, ↓reduceIte]
      ring
  · by_cases hkn : (k : ℕ) + 1 = n
    · have hrev0 : (Fin.rev k : ℕ) = 0 := by omega
      simp only [hk0, hkn, hrev0, ↓reduceIte]
    · have hrev0 : (Fin.rev k : ℕ) ≠ 0 := by omega
      have hrevn : (Fin.rev k : ℕ) + 1 ≠ n := by omega
      simp only [hk0, hkn, hrev0, hrevn, ↓reduceIte]
      have hcast : ((Fin.rev k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
        have hklt : (k : ℕ) + 1 ≤ n := k.isLt
        rw [Fin.val_rev, Nat.cast_sub hklt]
        push_cast
        ring
      rw [hcast]
      have hden : (n : ℝ) + 0.365 ≠ 0 := by positivity
      field_simp [hden]
      ring

private theorem half_rpow_inv_mem_Ioo {n : ℕ} (hn : 0 < n) :
    (0.5 : ℝ) ^ ((n : ℝ)⁻¹) ∈ Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hn_pos

/-- Every Filliben plotting position lies strictly in `(0, 1)`. -/
theorem fillibenPlottingPos_mem_Ioo {n : ℕ} (k : Fin n) :
    fillibenPlottingPos k ∈ Ioo (0 : ℝ) 1 := by
  have hn : 0 < n := Fin.pos k
  have hrpow := half_rpow_inv_mem_Ioo hn
  unfold fillibenPlottingPos
  split_ifs with h0 hlast
  · exact ⟨by linarith [hrpow.2], by linarith [hrpow.1]⟩
  · exact hrpow
  · have hden : (0 : ℝ) < (n : ℝ) + 0.365 := by positivity
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero h0
      exact_mod_cast this
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have : (k : ℕ) + 2 ≤ n := by omega
      have hcast : ((k : ℕ) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private theorem one_sub_half_rpow_inv_lt_mean_first {n : ℕ} (hn : 2 ≤ n) :
    1 - (0.5 : ℝ) ^ ((n : ℝ)⁻¹) < 1 / ((n : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  let x : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
  have hx_pos : 0 < x := by positivity
  have hbern : 1 + (m : ℝ) * x ≤ (1 + x) ^ m := one_add_mul_le_pow (by linarith) m
  have hpow_gt_two : (2 : ℝ) < (1 + x) ^ (m + 2) := by
    have hmul : (1 + x) ^ 2 * (1 + (m : ℝ) * x) ≤ (1 + x) ^ (m + 2) := by
      calc
        (1 + x) ^ 2 * (1 + (m : ℝ) * x)
            ≤ (1 + x) ^ 2 * (1 + x) ^ m := mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = (1 + x) ^ (m + 2) := by ring
    have hlin : (m + 2 : ℝ) * x = 1 := by
      dsimp [x]
      push_cast
      field_simp
    have hstrict : (2 : ℝ) < (1 + x) ^ 2 * (1 + (m : ℝ) * x) := by
      have hexp : (1 + x) ^ 2 * (1 + (m : ℝ) * x) =
          1 + (m + 2 : ℝ) * x + (2 * (m : ℝ) + 1) * x ^ 2 + (m : ℝ) * x ^ 3 := by ring
      rw [hexp, hlin]
      have hpos1 : 0 < (2 * (m : ℝ) + 1) * x ^ 2 := by positivity
      have hpos2 : 0 ≤ (m : ℝ) * x ^ 3 := by positivity
      linarith
    exact lt_of_lt_of_le hstrict hmul
  have hfrac : (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1)) ^ (m + 2) < 0.5 := by
    have hinv : (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1)) = (1 + x)⁻¹ := by
      dsimp [x]
      field_simp [hn_pos.ne']
    rw [hinv, inv_pow]
    have h2 : (0.5 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h2]
    exact inv_strictAnti₀ (by norm_num) hpow_gt_two
  have hlt : ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1) < (0.5 : ℝ) ^ (((m + 2 : ℕ) : ℝ)⁻¹) := by
    have hrpow := Real.rpow_lt_rpow (by positivity) hfrac (inv_pos.mpr hn_pos)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne',
      Real.rpow_one] at hrpow
    exact hrpow
  have h1 : 1 - ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1) = 1 / (((m + 2 : ℕ) : ℝ) + 1) := by
    field_simp
    ring
  linarith

private theorem one_sub_half_rpow_inv_lt_second_filliben {n : ℕ} (hn : 3 ≤ n) :
    1 - (0.5 : ℝ) ^ ((n : ℝ)⁻¹) < (2 - 0.3175) / ((n : ℝ) + 0.365) := by
  have h1 := one_sub_half_rpow_inv_lt_mean_first (by omega : 2 ≤ n)
  have h2 : (1 : ℝ) / ((n : ℝ) + 1) < (2 - 0.3175) / ((n : ℝ) + 0.365) := by
    have hden1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < (n : ℝ) + 0.365 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact h1.trans h2

/-- Filliben's plotting-position FPR labels are strictly increasing in downward rank `k` for every
sample size `n`, ensuring strictly increasing knot positions for Spline 1 (`main.tex`,
Section 2.2 and Section 3). -/
theorem fillibenPlottingPos_strictMono {n : ℕ} :
    StrictMono (fillibenPlottingPos (n := n)) := by
  intro k₁ k₂ hlt
  have hval : (k₁ : ℕ) < (k₂ : ℕ) := hlt
  have hn2 : 2 ≤ n := by omega
  by_cases h10 : (k₁ : ℕ) = 0
  · by_cases h2n : (k₂ : ℕ) + 1 = n
    · unfold fillibenPlottingPos
      have h20 : (k₂ : ℕ) ≠ 0 := by omega
      simp only [h10, h20, h2n, ↓reduceIte]
      have hlt_mean := one_sub_half_rpow_inv_lt_mean_first hn2
      have hhalf : (1 : ℝ) / ((n : ℝ) + 1) < 1 / 2 := by
        have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · have hn3 : 3 ≤ n := by omega
      have h20 : (k₂ : ℕ) ≠ 0 := by omega
      unfold fillibenPlottingPos
      simp only [h10, h20, h2n, ↓reduceIte]
      have hstep := one_sub_half_rpow_inv_lt_second_filliben hn3
      have hle : (2 - 0.3175 : ℝ) / ((n : ℝ) + 0.365) ≤
          (((k₂ : ℕ) + 1 : ℝ) - 0.3175) / ((n : ℝ) + 0.365) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hk2 : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h20)
        linarith
      exact lt_of_lt_of_le hstep hle
  · by_cases h2n : (k₂ : ℕ) + 1 = n
    · have hrev2_0 : (Fin.rev k₂ : ℕ) = 0 := by rw [Fin.val_rev]; omega
      have hrev1_0 : (Fin.rev k₁ : ℕ) ≠ 0 := by rw [Fin.val_rev]; omega
      have hrev1_n : (Fin.rev k₁ : ℕ) + 1 ≠ n := by rw [Fin.val_rev]; omega
      have hn3 : 3 ≤ n := by omega
      have hsym1 := fillibenPlottingPos_symm k₁
      have hsym2 := fillibenPlottingPos_symm k₂
      have hrev_cmp : fillibenPlottingPos (Fin.rev k₂) < fillibenPlottingPos (Fin.rev k₁) := by
        unfold fillibenPlottingPos
        simp only [hrev2_0, hrev1_0, hrev1_n, ↓reduceIte]
        have hstep := one_sub_half_rpow_inv_lt_second_filliben hn3
        have hle : (2 - 0.3175 : ℝ) / ((n : ℝ) + 0.365) ≤
            (((Fin.rev k₁ : ℕ) + 1 : ℝ) - 0.3175) / ((n : ℝ) + 0.365) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hpos : (1 : ℝ) ≤ ((Fin.rev k₁ : ℕ) : ℝ) := by
            exact_mod_cast (Nat.pos_of_ne_zero hrev1_0)
          linarith
        exact lt_of_lt_of_le hstep hle
      linarith
    · have h1n : (k₁ : ℕ) + 1 ≠ n := by omega
      have h20 : (k₂ : ℕ) ≠ 0 := by omega
      unfold fillibenPlottingPos
      simp only [h10, h1n, h20, h2n, ↓reduceIte]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have hcast : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hval
      linarith

/-- In the upper score tail (low-FPR regime `k < (n + 1) / 2`), Filliben's median plotting position
lies strictly below the mean plotting position `k / (n + 1)` (reflecting right-skewness of
`\mathrm{Beta}(k, n + 1 - k)` for `k < (n + 1) / 2`). -/
theorem fillibenPlottingPos_lt_meanPlottingPos {n : ℕ} (k : Fin n)
    (htail : 2 * ((k : ℕ) + 1) < n + 1) :
    fillibenPlottingPos k < meanPlottingPos k := by
  have hn2 : 2 ≤ n := by omega
  unfold fillibenPlottingPos meanPlottingPos
  by_cases h0 : (k : ℕ) = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_add]
    exact one_sub_half_rpow_inv_lt_mean_first hn2
  · have hlast : (k : ℕ) + 1 ≠ n := by omega
    simp only [h0, hlast, ↓reduceIte]
    have hden1 : (0 : ℝ) < (n : ℝ) + 0.365 := by positivity
    have hden2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have htail_cast : (2 : ℝ) * (((k : ℕ) : ℝ) + 1) < (n : ℝ) + 1 := by
      exact_mod_cast htail
    linarith

/-- Quantitative comparison at `p = 10^{-3}`, `n = 50,000`, `k = 50` (`main.tex`, Section 2.2,
lines 226–227): the relative Filliben shift from the naive label `k / n` is about `0.6%`
(strictly in `(0.6%, 0.7%)`), whereas the normal-approximation 95% relative half-width is about
`28%` (strictly in `(28%, 29%)`). -/
theorem filliben_vs_sampling_noise_50k :
    0.006 < |fillibenPlottingPos (⟨49, by decide⟩ : Fin 50000) -
        samplePlottingPos (⟨49, by decide⟩ : Fin 50000)| /
        samplePlottingPos (⟨49, by decide⟩ : Fin 50000) ∧
    |fillibenPlottingPos (⟨49, by decide⟩ : Fin 50000) -
        samplePlottingPos (⟨49, by decide⟩ : Fin 50000)| /
        samplePlottingPos (⟨49, by decide⟩ : Fin 50000) < 0.007 ∧
    0.28 < normalHalfWidth 0.001 50000 / 0.001 ∧
    normalHalfWidth 0.001 50000 / 0.001 < 0.29 := by
  let k : Fin 50000 := ⟨49, by decide⟩
  have hfill : fillibenPlottingPos k = (50 - 0.3175 : ℝ) / (50000 + 0.365) := by
    unfold fillibenPlottingPos
    simp [k]
    norm_num
  have hsamp : samplePlottingPos k = (0.001 : ℝ) := by
    unfold samplePlottingPos
    simp [k]
    norm_num
  have hshift1 : (0.006 : ℝ) < |fillibenPlottingPos k - samplePlottingPos k| /
      samplePlottingPos k := by
    rw [hfill, hsamp, abs_of_neg (by norm_num)]
    norm_num
  have hshift2 : |fillibenPlottingPos k - samplePlottingPos k| / samplePlottingPos k <
      (0.007 : ℝ) := by
    rw [hfill, hsamp, abs_of_neg (by norm_num)]
    norm_num
  have hsq_eq : normalHalfWidth 0.001 50000 ^ 2 = 4 * (0.001 * (1 - 0.001) / 50000) :=
    sq_normalHalfWidth (by norm_num) (by norm_num) (by norm_num)
  have hnonneg : 0 ≤ normalHalfWidth 0.001 50000 := normalHalfWidth_nonneg 0.001 50000
  have hnoise1 : (0.28 : ℝ) < normalHalfWidth 0.001 50000 / 0.001 := by
    have hlt : (0.00028 : ℝ) < normalHalfWidth 0.001 50000 := by nlinarith
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hnoise2 : normalHalfWidth 0.001 50000 / 0.001 < (0.29 : ℝ) := by
    have hlt : normalHalfWidth 0.001 50000 < (0.00029 : ℝ) := by nlinarith
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  exact ⟨hshift1, hshift2, hnoise1, hnoise2⟩

/-- The `Uniform(0, 1)` measure is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : ({x} : Set ℝ) ∩ Ioc 0 1 ⊆ {x} := Set.inter_subset_left
  have hvol : volume (({x} : Set ℝ) ∩ Ioc 0 1) = 0 :=
    measure_mono_null hsub (measure_singleton x)
  rw [hvol, mul_zero]

/-- Unconditional non-degenerate joint-hypothesis witness for the order-statistic fresh-sample FPR
distribution, expectation, and endpoint median theorems on `n = 10` i.i.d. `Uniform(0, 1)` benign
scores. -/
theorem nonvacuity_order_statistics_bias :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) ∧
    (∫ ω : Fin 10 → ℝ,
      rankFreshFPR (TauCeti.Probability.uniformMeasure 0 1) ⟨2, by decide⟩ ω
      ∂Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1) = 3 / 11) ∧
    ((Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)).map
      (fun ω : Fin 10 → ℝ ↦
        rankFreshFPR (TauCeti.Probability.uniformMeasure 0 1) 0 ω)).IsMedian
      (1 - (0.5 : ℝ) ^ ((10 : ℝ)⁻¹)) := by
  have hnull : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  have hind : iIndepFun (fun (i : Fin 10) (ω : Fin 10 → ℝ) ↦ ω i)
      (Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 10,
      HasLaw (fun ω : Fin 10 → ℝ ↦ ω i) (TauCeti.Probability.uniformMeasure 0 1)
        (Measure.pi (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1)) := fun i ↦
    (measurePreserving_eval (fun _ : Fin 10 ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
  refine ⟨hnull, ?_, ?_⟩
  · have hint := integral_rankFreshFPR_eq_meanPlottingPos hind hlaw ⟨2, by decide⟩
    unfold meanPlottingPos at hint
    simpa using (by norm_num at hint; exact hint)
  · simpa using isMedian_rankFreshFPR_largest (m := 9) hind hlaw

end Papers.arxiv_2607_05481
