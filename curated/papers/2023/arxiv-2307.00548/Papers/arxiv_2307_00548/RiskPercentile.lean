module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Robust Target
   Localization in 2D: A Value-at-Risk Approach", arXiv:2307.00548 (v1),
   https://arxiv.org/abs/2307.00548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Fin.DescendingSort
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Tactic
import TauCeti.Probability.Quantile.Finite

/-!
# Empirical Value-at-Risk and Percentile Target Localization Objective

Section 2 of Domingos and Xavier (`arXiv:2307.00548v1`): the `L`-th descending
percentile function `p_L(z)` on `Fin M → ℝ`, its equivalence to the empirical Value-at-Risk
`rvValueAtRisk` at confidence level `β = 1 - L / M` on `empiricalMeasureOfFintype`, the
range-deviation loss `rangeDeviationLoss`, and the Value-at-Risk target localization problem.

## Main declarations

* `Papers.arxiv_2307_00548.percentile`: `L`-th largest entry of `z : Fin M → ℝ` (the largest
  entry remaining after discarding the `L` largest entries).
* `Papers.arxiv_2307_00548.percentile_eq_rvValueAtRisk_empiricalMeasure`: equivalence between the
  empirical `(1 - L / M)`-VaR on `empiricalMeasureOfFintype` and `percentile`.
* `Papers.arxiv_2307_00548.rangeDeviationLoss`: range measurement residual `|y - ‖x - a‖|`.
* `Papers.arxiv_2307_00548.rpteObjective`: percentile objective `p_L {|y_m - ‖x - a_m‖|}`.
* `Papers.arxiv_2307_00548.rpteMinimizers`: solution set `arg min_x p_L {|y_m - ‖x - a_m‖|}`.

## Source correspondence

* `arXiv:2307.00548v1`:
  - Section 1, Eqs. (1)–(3):
    `percentile`, `percentile_zero`, `percentile_last`, `percentile_mem_range`,
    `percentile_eq_iff_exists_outlierSet`.
  - Section 2.1, Eqs. (4)–(9):
    `empiricalDistribution`, `percentile_eq_rvValueAtRisk_empiricalMeasure`.
  - Section 2.2, Eqs. (10)–(11) and the sampled localization VaR formulation:
    `rangeDeviationLoss`, `rpteObjective`, `rpteObjective_eq_rvValueAtRisk`, `rpteMinimizers`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Tuple
open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_00548

/-! ### Percentile Function and Order-Statistic Characterization -/

/-- The `L`-th descending percentile of a vector `z : Fin M → ℝ` (for `L < M`), returning the
`(L)`-th entry of `z` sorted in non-increasing order, i.e. the largest entry remaining after
discarding the `L` largest entries. -/
noncomputable def percentile {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) : ℝ :=
  Tuple.descendingSort z ⟨L, hL⟩

/-- Definitional unfolding of `percentile`. -/
theorem percentile_def {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) :
    percentile L hL z = Tuple.descendingSort z ⟨L, hL⟩ := rfl

/-- `percentile` agrees with the `(M - 1 - L)`-th ascending order statistic
`TauCeti.orderStatistic`. -/
theorem percentile_eq_orderStatistic {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) :
    percentile L hL z = TauCeti.orderStatistic (⟨L, hL⟩ : Fin M).rev z := by
  rw [percentile_def, Tuple.descendingSort_apply_eq_orderStatistic_rev]

/-- When `L = 0`, `percentile 0 hL z` is the maximum entry of `z`. -/
@[simp]
theorem percentile_zero {M : ℕ} [NeZero M] (hL : 0 < M) (z : Fin M → ℝ) :
    percentile 0 hL z = Finset.univ.sup' Finset.univ_nonempty z := by
  rw [percentile_def]
  exact Tuple.descendingSort_zero z

/-- When `L = M - 1` (written `M + 1` with `L = M`), `percentile` is the minimum entry of `z`. -/
@[simp]
theorem percentile_last {M : ℕ} (hL : M < M + 1) (z : Fin (M + 1) → ℝ) :
    percentile M hL z = Finset.univ.inf' Finset.univ_nonempty z := by
  rw [percentile_def]
  exact Tuple.descendingSort_last z

/-- `percentile L hL z` is achieved by the coordinate `Tuple.sortDesc z ⟨L, hL⟩`. -/
theorem percentile_eq_apply_sortDesc {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) :
    percentile L hL z = z (Tuple.sortDesc z ⟨L, hL⟩) := by
  rw [percentile_def, Tuple.descendingSort_apply]

/-- `percentile L hL z` lies in the range of `z`. -/
theorem percentile_mem_range {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) :
    percentile L hL z ∈ Set.range z := by
  exact ⟨Tuple.sortDesc z ⟨L, hL⟩, (percentile_eq_apply_sortDesc L hL z).symm⟩

/-- Monotonicity of `percentile L hL` with respect to pointwise coordinatewise inequalities. -/
theorem percentile_le_percentile {M : ℕ} (L : ℕ) (hL : L < M) {z w : Fin M → ℝ}
    (hzw : ∀ m, z m ≤ w m) : percentile L hL z ≤ percentile L hL w := by
  classical
  rw [percentile_def, percentile_def, Tuple.le_descendingSort_iff]
  have hlt : L < (Finset.univ.filter fun i : Fin M ↦ Tuple.descendingSort z ⟨L, hL⟩ ≤ z i).card :=
    (Tuple.le_descendingSort_iff z ⟨L, hL⟩ (Tuple.descendingSort z ⟨L, hL⟩)).mp le_rfl
  refine hlt.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (hzw i)

/-- Threshold characterization of `percentile`: `t ≤ percentile L hL z` iff strictly more than
`L` entries of `z` are at least `t`. -/
theorem le_percentile_iff {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) (t : ℝ) :
    t ≤ percentile L hL z ↔ L < (Finset.univ.filter fun i : Fin M ↦ t ≤ z i).card :=
  Tuple.le_descendingSort_iff z ⟨L, hL⟩ t

/-- Strict threshold characterization of `percentile`: `t < percentile L hL z` iff strictly more
than `L` entries of `z` exceed `t`. -/
theorem lt_percentile_iff {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ) (t : ℝ) :
    t < percentile L hL z ↔ L < (Finset.univ.filter fun i : Fin M ↦ t < z i).card :=
  Tuple.lt_descendingSort_iff z ⟨L, hL⟩ t

/-- Outlier-subset characterization: `percentile L hL z = z m₀` iff there exists an outlier index
set `O : Finset (Fin M)` of cardinality `L` avoiding `m₀` such that `z m₀ ≤ z j` for all `j ∈ O`
and `z j ≤ z m₀` for all `j ∈ Oᶜ`. -/
theorem percentile_eq_iff_exists_outlierSet {M : ℕ} (L : ℕ) (hL : L < M) (z : Fin M → ℝ)
    (m₀ : Fin M) :
    percentile L hL z = z m₀ ↔
      ∃ O : Finset (Fin M), O.card = L ∧ m₀ ∉ O ∧
        (∀ j ∈ O, z m₀ ≤ z j) ∧ (∀ j ∈ Oᶜ, z j ≤ z m₀) := by
  classical
  constructor
  · intro heq
    let σ := Tuple.sortDesc z
    let k₀ : Fin M := ⟨L, hL⟩
    let O : Finset (Fin M) := (Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < L).image σ
    have hO_card : O.card = L := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hsub : (Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < L) = Finset.Iio k₀ := by
        ext j; simp [k₀, Fin.lt_def]
      rw [hsub, Fin.card_Iio]
    by_cases hmO : m₀ ∈ O
    · let m₁ := σ k₀
      have hm₁_mem : m₁ ∉ O := by
        rw [Finset.mem_image]
        rintro ⟨i, hi, heq_i⟩
        have hlt : (i : ℕ) < L := (Finset.mem_filter.mp hi).2
        have : i = k₀ := σ.injective heq_i
        subst this
        exact Nat.lt_irrefl L hlt
      let O' := insert m₁ (O.erase m₀)
      have hO'_card : O'.card = L := by
        have hm₁_not_erase : m₁ ∉ O.erase m₀ := fun h ↦ hm₁_mem (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hm₁_not_erase, Finset.card_erase_of_mem hmO, hO_card]
        have h0 : 0 < O.card := Finset.card_pos.mpr ⟨m₀, hmO⟩
        omega
      have hm₀_not_O' : m₀ ∉ O' := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hm₁_mem hmO
        · exact (Finset.mem_erase.mp h').1 rfl
      have hzm₁ : z m₁ = z m₀ := by
        rw [← heq, percentile_eq_apply_sortDesc]
      refine ⟨O', hO'_card, hm₀_not_O', ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · rw [hzm₁]
        · have hjO : j ∈ O := Finset.mem_of_mem_erase hj'
          rw [Finset.mem_image] at hjO
          rcases hjO with ⟨i, hi, rfl⟩
          have hlt : (i : ℕ) < L := (Finset.mem_filter.mp hi).2
          have hik : i ≤ k₀ := Fin.le_def.mpr (by simpa [k₀] using hlt.le)
          have hanti := Tuple.antitone_descendingSort z hik
          rw [← percentile_def, heq, Tuple.descendingSort_apply] at hanti
          exact hanti
      · intro j hj
        rw [Finset.mem_compl] at hj
        by_cases hjm₀ : j = m₀
        · subst hjm₀; exact le_rfl
        · have hj_not_O : j ∉ O := by
            intro hjO
            apply hj
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjm₀, hjO⟩)
          let i := σ.symm j
          have hi_ge : k₀ ≤ i := by
            by_contra hlt
            rw [not_le, Fin.lt_def] at hlt
            exact hj_not_O (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σ.apply_symm_apply j⟩)
          have hanti := Tuple.antitone_descendingSort z hi_ge
          rw [Tuple.descendingSort_symm_apply] at hanti
          have hk₀_eq : Tuple.descendingSort z k₀ = z m₀ := by
            rw [← percentile_def, heq]
          rwa [hk₀_eq] at hanti
    · refine ⟨O, hO_card, hmO, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_image] at hj
        rcases hj with ⟨i, hi, rfl⟩
        have hlt : (i : ℕ) < L := (Finset.mem_filter.mp hi).2
        have hik : i ≤ k₀ := Fin.le_def.mpr (by simpa [k₀] using hlt.le)
        have hanti := Tuple.antitone_descendingSort z hik
        rw [← percentile_def, heq, Tuple.descendingSort_apply] at hanti
        exact hanti
      · intro j hj
        rw [Finset.mem_compl] at hj
        let i := σ.symm j
        have hi_ge : k₀ ≤ i := by
          by_contra hlt
          rw [not_le, Fin.lt_def] at hlt
          exact hj (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σ.apply_symm_apply j⟩)
        have hanti := Tuple.antitone_descendingSort z hi_ge
        rw [Tuple.descendingSort_symm_apply] at hanti
        have hk₀_eq : Tuple.descendingSort z k₀ = z m₀ := by
          rw [← percentile_def, heq]
        rwa [hk₀_eq] at hanti
  · rintro ⟨O, hO_card, hmOc, hge, hle⟩
    have hcard_c : Oᶜ.card = M - L := by
      rw [Finset.card_compl, Fintype.card_fin, hO_card]
    have h1 : percentile L hL z ≤ z m₀ := by
      by_contra hlt
      rw [not_le, lt_percentile_iff] at hlt
      have hsub : (Finset.univ.filter fun i : Fin M ↦ z m₀ < z i) ⊆ O := by
        intro i hi
        rw [Finset.mem_filter] at hi
        by_contra hiO
        have hiOc : i ∈ Oᶜ := Finset.mem_compl.mpr hiO
        exact absurd (hle i hiOc) hi.2.not_ge
      have hcard_le := Finset.card_le_card hsub
      omega
    have h2 : z m₀ ≤ percentile L hL z := by
      rw [le_percentile_iff]
      have hsub : insert m₀ O ⊆ Finset.univ.filter fun i : Fin M ↦ z m₀ ≤ z i := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hiO
        · exact le_rfl
        · exact hge i hiO
      have hcard_ins : (insert m₀ O).card = L + 1 := by
        rw [Finset.card_insert_of_notMem hmOc, hO_card]
      have := Finset.card_le_card hsub
      omega
    exact le_antisymm h1 h2

/-! ### Empirical Value-at-Risk Equivalence -/

/-- The empirical cumulative distribution function for finite observations `z : Fin M → ℝ`. -/
noncomputable def empiricalDistribution {M : ℕ} (z : Fin M → ℝ) (u : ℝ) : ℝ :=
  ((Finset.univ.filter fun m : Fin M ↦ z m ≤ u).card : ℝ) / (M : ℝ)

/-- Definitional unfolding of `empiricalDistribution`. -/
theorem empiricalDistribution_def {M : ℕ} (z : Fin M → ℝ) (u : ℝ) :
    empiricalDistribution z u =
      ((Finset.univ.filter fun m : Fin M ↦ z m ≤ u).card : ℝ) / (M : ℝ) := rfl

/-- The empirical CDF of `TauCeti.Probability.empiricalMeasureOfFintype z` coincides with
`empiricalDistribution z`. -/
theorem cdf_empiricalMeasureOfFintype_eq {M : ℕ} [NeZero M] (z : Fin M → ℝ) (u : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ) u =
      empiricalDistribution z u := by
  classical
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic,
    ENNReal.toReal_mul, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ by
      simp only [Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp)]
  have hsum : (∑ i : Fin M, ((Set.Iic u).indicator (1 : ℝ → ℝ≥0∞) (z i)).toReal) =
      ((Finset.univ.filter fun m : Fin M ↦ z m ≤ u).card : ℝ) := by
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    have hite : ∀ i : Fin M,
        (if z i ≤ u then (1 : ℝ≥0∞) else 0).toReal = if z i ≤ u then (1 : ℝ) else 0 := by
      intro i; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_boole]
  rw [hsum, empiricalDistribution_def, inv_mul_eq_div]

/-- The empirical `β`-Value-at-Risk of finite observations `z : Fin M → ℝ` at confidence level
`β = 1 - L / M` (with `L < M`) equals the `L`-th descending percentile `percentile L hL z`. -/
theorem percentile_eq_rvValueAtRisk_empiricalMeasure {M : ℕ} [NeZero M] (L : ℕ)
    (hL : L < M) (z : Fin M → ℝ) :
    ProbabilityTheory.rvValueAtRisk
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ)
      (1 - (L : ℝ) / (M : ℝ)) id = percentile L hL z := by
  classical
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply, Measure.map_id]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · rw [Nat.cast_zero, zero_div, sub_zero, Measure.quantile_def, percentile_zero]
    have hset : {x : ℝ | 1 ≤ ProbabilityTheory.cdf
          (TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ) x} =
        Set.Ici (Finset.univ.sup' Finset.univ_nonempty z) := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_empiricalMeasureOfFintype_eq,
        empiricalDistribution_def, one_le_div hM_pos, Nat.cast_le]
      constructor
      · intro hcard
        have hle : M ≤ (Finset.univ.filter fun m : Fin M ↦ z m ≤ x).card := hcard
        have huniv : (Finset.univ.filter fun m : Fin M ↦ z m ≤ x) = Finset.univ :=
          Finset.eq_univ_of_card _
            (by simpa [Fintype.card_fin] using
              le_antisymm ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M)) hle)
        refine (Finset.sup'_le_iff Finset.univ_nonempty z).mpr fun m hm ↦ ?_
        have hm' : m ∈ Finset.univ.filter (fun m : Fin M ↦ z m ≤ x) := by
          rw [huniv]; exact hm
        exact (Finset.mem_filter.mp hm').2
      · intro hsup
        have hsub : Finset.univ ⊆ Finset.univ.filter (fun m : Fin M ↦ z m ≤ x) := by
          intro m hm
          exact Finset.mem_filter.mpr ⟨hm, (Finset.le_sup' z hm).trans hsup⟩
        simpa [Fintype.card_fin] using Finset.card_le_card hsub
    rw [hset, csInf_Ici]
  · have hβ_mem : 1 - (L : ℝ) / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · rw [sub_pos, div_lt_one hM_pos]
        exact Nat.cast_lt.mpr hL
      · rw [sub_lt_self_iff]
        exact div_pos (Nat.cast_pos.mpr hL_pos) hM_pos
    have hs : ∀ᵐ y ∂(TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ),
        y ∈ Finset.univ.image z := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
      intro m _
      exact Measure.ae_smul_measure (by simp) _
    rw [Measure.quantile_eq_iff_of_ae_mem_finset
      (μ := (TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ)) hs hβ_mem]
    constructor
    · refine ⟨Finset.mem_image.mpr ⟨Tuple.sortDesc z ⟨L, hL⟩, Finset.mem_univ _,
        (percentile_eq_apply_sortDesc L hL z).symm⟩, ?_⟩
      rw [cdf_empiricalMeasureOfFintype_eq, empiricalDistribution_def]
      have hdisj : Disjoint (Finset.univ.filter fun m : Fin M ↦ z m ≤ percentile L hL z)
          (Finset.univ.filter fun m : Fin M ↦ percentile L hL z < z m) := by
        rw [Finset.disjoint_filter]
        intro m _ h1 h2; exact absurd h1 h2.not_ge
      have hunion : Finset.univ.filter (fun m : Fin M ↦ z m ≤ percentile L hL z) ∪
          Finset.univ.filter (fun m : Fin M ↦ percentile L hL z < z m) = Finset.univ := by
        ext m; simp [le_or_gt]
      have hgt_card : (Finset.univ.filter fun m : Fin M ↦ percentile L hL z < z m).card ≤ L := by
        by_contra hnot
        rw [not_le, ← lt_percentile_iff L hL] at hnot
        exact (lt_irrefl _) hnot
      have hsum_card : (Finset.univ.filter fun m : Fin M ↦ z m ≤ percentile L hL z).card +
          (Finset.univ.filter fun m : Fin M ↦ percentile L hL z < z m).card = M := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      have hge_nat : M - L ≤ (Finset.univ.filter fun m : Fin M ↦ z m ≤ percentile L hL z).card := by
        omega
      have hge_real : (M : ℝ) - (L : ℝ) ≤
          ((Finset.univ.filter fun m : Fin M ↦ z m ≤ percentile L hL z).card : ℝ) := by
        rw [← Nat.cast_sub hL.le]
        exact Nat.cast_le.mpr hge_nat
      rw [le_div_iff₀ hM_pos]
      calc
        (1 - (L : ℝ) / (M : ℝ)) * (M : ℝ) = (M : ℝ) - (L : ℝ) := by field_simp
        _ ≤ _ := hge_real
    · rintro y ⟨_, hy_cdf⟩
      rw [cdf_empiricalMeasureOfFintype_eq, empiricalDistribution_def] at hy_cdf
      have hcard_le : M - L ≤ (Finset.univ.filter fun m : Fin M ↦ z m ≤ y).card := by
        have h1 : (M : ℝ) - (L : ℝ) ≤
            ((Finset.univ.filter fun m : Fin M ↦ z m ≤ y).card : ℝ) := by
          have := mul_le_mul_of_nonneg_right hy_cdf hM_pos.le
          rw [div_mul_cancel₀ _ hM_pos.ne'] at this
          linarith [show (1 - (L : ℝ) / (M : ℝ)) * (M : ℝ) = (M : ℝ) - (L : ℝ) by
            field_simp]
        rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hL.le]
        exact h1
      by_contra hlt
      rw [not_le, lt_percentile_iff] at hlt
      have hdisj : Disjoint (Finset.univ.filter fun m : Fin M ↦ z m ≤ y)
          (Finset.univ.filter fun m : Fin M ↦ y < z m) := by
        rw [Finset.disjoint_filter]
        intro m _ h1 h2; exact absurd h1 h2.not_ge
      have hsum_card := Finset.card_union_of_disjoint hdisj
      have hunion_le : (Finset.univ.filter (fun m : Fin M ↦ z m ≤ y) ∪
          Finset.univ.filter (fun m : Fin M ↦ y < z m)).card ≤ M :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
      omega

/-! ### Range-Based Localization Loss and Objective -/

/-- Range-measurement deviation loss `|y - ‖x - a‖|` at target position `x` for anchor `a` and
range measurement `y`. -/
noncomputable def rangeDeviationLoss {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  |y - ‖x - a‖|

/-- Definitional unfolding of `rangeDeviationLoss`. -/
theorem rangeDeviationLoss_def {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    rangeDeviationLoss a y x = |y - ‖x - a‖| := rfl

@[simp, grind =]
theorem rangeDeviationLoss_apply {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    rangeDeviationLoss a y x = |y - ‖x - a‖| := rfl

/-- Continuity of `rangeDeviationLoss a y`. -/
theorem continuous_rangeDeviationLoss {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) (y : ℝ) :
    Continuous (rangeDeviationLoss a y) := by
  exact Continuous.abs
    (continuous_const.sub (continuous_norm.comp (continuous_id.sub continuous_const)))

/-- The RPTE percentile objective `p_L {|y_m - ‖x - a_m‖|}` for anchors `a : Fin M → ℝ^D`,
measurements `y : Fin M → ℝ`, and known outlier count `L < M`. -/
noncomputable def rpteObjective {D M : ℕ} (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  percentile L hL fun m ↦ rangeDeviationLoss (a m) (y m) x

/-- Definitional unfolding of `rpteObjective`. -/
theorem rpteObjective_def {D M : ℕ} (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    rpteObjective L hL a y x = percentile L hL fun m ↦ rangeDeviationLoss (a m) (y m) x := rfl

/-- Solution set `arg min_x rpteObjective L hL a y x` of global minimizers. -/
def rpteMinimizers {D M : ℕ} (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {x | IsMinOn (rpteObjective L hL a y) Set.univ x}

/-- Definitional unfolding of `rpteMinimizers`. -/
theorem rpteMinimizers_def {D M : ℕ} (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) :
    rpteMinimizers L hL a y = {x | IsMinOn (rpteObjective L hL a y) Set.univ x} := rfl

@[simp, grind =]
theorem mem_rpteMinimizers_iff {D M : ℕ} (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ rpteMinimizers L hL a y ↔ ∀ x', rpteObjective L hL a y x ≤ rpteObjective L hL a y x' := by
  simp [rpteMinimizers, IsMinOn, IsMinFilter]

/-- Equivalence between `rpteObjective` and the empirical `(1 - L / M)`-VaR of the range loss
across observed anchor-measurement pairs `(a_m, y_m)`. -/
theorem rpteObjective_eq_rvValueAtRisk {D M : ℕ} [NeZero M] (L : ℕ) (hL : L < M)
    (a : Fin M → EuclideanSpace ℝ (Fin D)) (y : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ProbabilityTheory.rvValueAtRisk
      (TauCeti.Probability.empiricalMeasureOfFintype (fun m ↦ (a m, y m)) :
        Measure (EuclideanSpace ℝ (Fin D) × ℝ))
      (1 - (L : ℝ) / (M : ℝ)) (fun z ↦ rangeDeviationLoss z.1 z.2 x) =
      rpteObjective L hL a y x := by
  let g : EuclideanSpace ℝ (Fin D) × ℝ → ℝ := fun z ↦ rangeDeviationLoss z.1 z.2 x
  have hg_cont : Continuous g := by
    change Continuous fun z : EuclideanSpace ℝ (Fin D) × ℝ ↦ |z.2 - ‖x - z.1‖|
    exact (continuous_snd.sub (continuous_norm.comp (continuous_const.sub continuous_fst))).abs
  have hg_meas : Measurable g := hg_cont.measurable
  have hmap : (TauCeti.Probability.empiricalMeasureOfFintype (fun m ↦ (a m, y m)) :
      Measure (EuclideanSpace ℝ (Fin D) × ℝ)).map g =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun m ↦ rangeDeviationLoss (a m) (y m) x) : Measure ℝ) := by
    have hprob := TauCeti.Probability.map_empiricalMeasureOfFintype hg_meas
      (fun m ↦ (a m, y m))
    have hto := congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) hprob
    simpa only [ProbabilityMeasure.toMeasure_map, Function.comp_def, g] using hto
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply, hmap]
  have h := percentile_eq_rvValueAtRisk_empiricalMeasure L hL
    (fun m ↦ rangeDeviationLoss (a m) (y m) x)
  rw [rpteObjective_def]
  simpa only [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    Measure.map_id] using h

end Papers.arxiv_2307_00548
