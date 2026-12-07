module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.Defs

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Real

/-!
# Foundational Conformal Prediction Set and Adjusted $p$-Value Properties

Formalizes the foundational conformal coverage, order-statistic threshold, $\mathcal{I}$-adjusted
$p$-value, informative FDR dominance, `InfoSP` informativeness, classification post-processing, and
iterative Benjamini--Hochberg properties (Section 2, Section 3.1, and Section 5) of Gazin, Heller,
Marandon, and Roquain, *Selecting informative conformal prediction sets with false coverage rate
control* (`arXiv:2403.12295v2`, `GHRM24_Rev.tex`).

## Main declarations

- **Marginal coverage, full-selection FCR, and order-statistic threshold**:
  `marginal_coverage_of_superUniform`, `fullSelection_fcr_le`,
  `conformalPredSet_fullCalibratedPValue_eq_setOf_le`,
  `conformalPredSet_fullCalibratedPValue_eq_setOf_le_real`.
- **Right-continuity, threshold equivalence, monotonicity, and super-uniformity of
  `adjustedPValue`**: `isRightContInformativeAt_of_finite`, `isLeast_adjustedPValue`,
  `adjustedPValue_le_iff`, `adjustedPValue_le_iff_Ioc_of_interval`,
  `adjustedPValue_mono_of_downward`, `measureReal_adjustedPValue_le_of_notMem_sUnion`,
  `adjustedPValue_excludeOne`.
- **Informative FDR dominance, `InfoSP` informativeness, post-processing, and iterative BH**:
  `informativeFDP_le_selectiveFCP`, `informativeFDR_le_selectiveFCR`, `infoSPProc_isInformative`,
  `infoSPProc_isInformative_Ioc_of_interval`, `selectiveFCP_postProcessClassif_le`,
  `postProcessClassif_isInformative`, `iterativeBH_eq_infoSPSelection`,
  `infoSP_prelim_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex` (`arXiv:2403.12295v2`):
- `\eqref{equ-marginalcov}`, `\eqref{globalFCRcontrol}`, `\label{rem:caldepth}`,
  `\eqref{predictionsetthreshold}`: `marginal_coverage_of_superUniform`, `fullSelection_fcr_le`,
  `conformalPredSet_fullCalibratedPValue_eq_setOf_le`,
  `conformalPredSet_fullCalibratedPValue_eq_setOf_le_real`.
- `\label{assI}`, `\label{lem:monotonicityq}`, `\label{rem:adjpvalues}`:
  `isRightContInformativeAt_of_finite`, `isLeast_adjustedPValue`, `adjustedPValue_le_iff`,
  `adjustedPValue_mono_of_downward`, `measureReal_adjustedPValue_le_of_notMem_sUnion`,
  `adjustedPValue_excludeOne`.
- `\label{lem:FDRsmallerFCR}`, `\label{def:basic}`, `\label{rem:iterativeBH}`:
  `informativeFDP_le_selectiveFCP`, `informativeFDR_le_selectiveFCR`, `infoSPProc_isInformative`,
  `selectiveFCP_postProcessClassif_le`, `iterativeBH_eq_infoSPSelection`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Marginal coverage and full-selection FCR control -/

section ConformalPredictionSets

/-- Marginal coverage from super-uniformity of the conformal `p`-value at the true label. -/
theorem marginal_coverage_of_superUniform {Ω 𝒴 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : 𝒴 → Ω → ℝ) (Y : Ω → 𝒴) (α : ℝ)
    (hmeas : MeasurableSet {ω | p (Y ω) ω ≤ α})
    (hsup : μ.real {ω | p (Y ω) ω ≤ α} ≤ α) :
    1 - α ≤ μ.real {ω | Y ω ∈ conformalPredSet (fun y ↦ p y ω) α} := by
  have hcompl : {ω | Y ω ∈ conformalPredSet (fun y ↦ p y ω) α} = {ω | p (Y ω) ω ≤ α}ᶜ := by
    ext ω
    simp [mem_conformalPredSet_iff, not_le]
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith

/-- Marginal coverage from super-uniformity when `ω ↦ p (Y ω) ω` is measurable. -/
theorem marginal_coverage_of_superUniform_measurable {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : 𝒴 → Ω → ℝ) (Y : Ω → 𝒴) (α : ℝ)
    (hmeas : Measurable fun ω ↦ p (Y ω) ω)
    (hsup : μ.real {ω | p (Y ω) ω ≤ α} ≤ α) :
    1 - α ≤ μ.real {ω | Y ω ∈ conformalPredSet (fun y ↦ p y ω) α} :=
  marginal_coverage_of_superUniform p Y α (measurableSet_le hmeas measurable_const) hsup

/-- Marginal coverage for a deterministic label `y`. -/
theorem marginal_coverage_of_superUniform_const {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : 𝒴 → Ω → ℝ) (y : 𝒴) (α : ℝ)
    (hmeas : Measurable (p y)) (hsup : μ.real {ω | p y ω ≤ α} ≤ α) :
    1 - α ≤ μ.real {ω | y ∈ conformalPredSet (fun z ↦ p z ω) α} :=
  marginal_coverage_of_superUniform_measurable p (fun _ ↦ y) α hmeas hsup

/-- Full-selection FCR control: under marginal super-uniformity of each test coordinate,
reporting `conformalPredSet (p i · ω) α` for all `i : ι` has FCR at most `α`. -/
theorem fullSelection_fcr_le {ι Ω 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : ι → 𝒴 → Ω → ℝ) (Y : ι → Ω → 𝒴) (α : ℝ)
    (hmeas : ∀ i, Measurable fun ω ↦ p i (Y i ω) ω)
    (hsup : ∀ i, μ.real {ω | p i (Y i ω) ω ≤ α} ≤ α) :
    ∫ ω, (∑ i : ι,
      @ite ℝ (Y i ω ∉ conformalPredSet (fun y ↦ p i y ω) α)
        (Classical.propDecidable _) 1 0) /
      (Fintype.card ι : ℝ) ∂μ ≤ α := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hint : ∀ i : ι, Integrable (fun ω ↦
      if p i (Y i ω) ω ≤ α then (1 : ℝ) else 0) μ := by
    intro i
    refine Integrable.of_bound ?_ 1 (ae_of_all μ fun ω ↦ ?_)
    · exact (Measurable.ite (measurableSet_le (hmeas i) measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> norm_num
  have hcongr : (fun ω ↦ (∑ i : ι,
        @ite ℝ (Y i ω ∉ conformalPredSet (fun y ↦ p i y ω) α)
          (Classical.propDecidable _) 1 0) / (Fintype.card ι : ℝ)) =
      fun ω ↦ (∑ i : ι, if p i (Y i ω) ω ≤ α then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) := by
    ext ω
    congr 2
    ext i
    simp [mem_conformalPredSet_iff]
  rw [hcongr, integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint i, div_le_iff₀ hcard_pos]
  have hterm : ∀ i : ι,
      (∫ ω, (if p i (Y i ω) ω ≤ α then (1 : ℝ) else 0) ∂μ) ≤ α := by
    intro i
    have hms : MeasurableSet {ω | p i (Y i ω) ω ≤ α} :=
      measurableSet_le (hmeas i) measurable_const
    have h_ind : (fun ω ↦ if p i (Y i ω) ω ≤ α then (1 : ℝ) else 0) =
        {ω | p i (Y i ω) ω ≤ α}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [Set.indicator_apply]
    rw [h_ind, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]
    exact hsup i
  calc ∑ i : ι, ∫ ω, (if p i (Y i ω) ω ≤ α then (1 : ℝ) else 0) ∂μ
      ≤ ∑ _i : ι, α := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = α * (Fintype.card ι : ℝ) := by simp [mul_comm]

end ConformalPredictionSets


/-! ### 2. Order-statistic threshold representation -/

section ConformalPValues

private theorem card_filter_lt_iff_le_orderStat {n : ℕ} (s : Fin n → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) (t : ℝ) :
    n + 1 - k ≤ #(Finset.univ.filter fun j : Fin n ↦ t ≤ s j) ↔
      t ≤ calScoreOrderStatReal s k := by
  classical
  have hk_idx : k - 1 < n := by omega
  let idx : Fin n := ⟨k - 1, hk_idx⟩
  have hcard_part :
      #(Finset.univ.filter fun j : Fin n ↦ t ≤ s j) +
        #(Finset.univ.filter fun j : Fin n ↦ s j < t) = n := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ t ≤ s j)
        (Finset.univ.filter fun j : Fin n ↦ s j < t) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun j : Fin n ↦ t ≤ s j) ∪
        (Finset.univ.filter fun j : Fin n ↦ s j < t) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt t (s j)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hperm : #(Finset.univ.filter fun j : Fin n ↦ s j < t) =
      #(Finset.univ.filter fun j : Fin n ↦ (s ∘ Tuple.sort s) j < t) := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp (Tuple.sort s) fun j ↦ if s j < t then (1 : ℕ) else 0).symm
  have hlt_iff : k - 1 < #(Finset.univ.filter fun j : Fin n ↦ s j < t) ↔
      (s ∘ Tuple.sort s) idx < t := by
    rw [hperm]
    exact Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort s)
      (j := idx) (a := t)
  have hle_iff : t ≤ (s ∘ Tuple.sort s) idx ↔
      #(Finset.univ.filter fun j : Fin n ↦ s j < t) ≤ k - 1 := by
    rw [← not_lt, ← hlt_iff, not_lt]
  have hreal : calScoreOrderStatReal s k = (s ∘ Tuple.sort s) idx := by
    rw [calScoreOrderStatReal_def]
    split_ifs with h
    · rfl
    · exact absurd ⟨hk1, hk2⟩ h
  rw [hreal, hle_iff]
  omega

/-- Order-statistic representation of the full-calibrated conformal prediction set at level
`α ∈ [0, 1]`: equals the score sublevel set at the `⌈(1 - α) * (n + 1)⌉₊`-th calibration
order statistic in `EReal`. -/
theorem conformalPredSet_fullCalibratedPValue_eq_setOf_le {n : ℕ} {𝒳 𝒴 : Type*}
    (S : 𝒴 → 𝒳 → ℝ) (Xcal : Fin n → 𝒳) (Ycal : Fin n → 𝒴) (x : 𝒳)
    {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    conformalPredSet (fullCalibratedPValue S Xcal Ycal x) α =
      {y : 𝒴 | (S y x : EReal) ≤ calScoreOrderStat (fun j ↦ S (Ycal j) (Xcal j))
        ⌈(1 - α) * ((n : ℝ) + 1)⌉₊} := by
  classical
  ext y
  rw [mem_conformalPredSet_iff, fullCalibratedPValue_def]
  simp only [Set.mem_ofPred_eq, Fintype.card_fin]
  set s : Fin n → ℝ := fun j ↦ S (Ycal j) (Xcal j)
  set c : ℕ := #(Finset.univ.filter fun j : Fin n ↦ S y x ≤ s j)
  set k : ℕ := ⌈(1 - α) * ((n : ℝ) + 1)⌉₊
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h_gt_iff : α < ((1 + c : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ↔
      (n + 1 : ℕ) - k ≤ c := by
    have hk_ceil : ∀ m : ℕ, k ≤ m ↔ (1 - α) * ((n : ℝ) + 1) ≤ m := fun m ↦ Nat.ceil_le
    have hc_le : c ≤ n := by
      simpa using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ S y x ≤ s j)
    rw [lt_div_iff₀ hn_pos]
    have hmul : α * ((n + 1 : ℕ) : ℝ) < ((1 + c : ℕ) : ℝ) ↔
        ((n - c : ℕ) : ℝ) < (1 - α) * ((n : ℝ) + 1) := by
      have hcast : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc_le
      push_cast
      rw [hcast]
      constructor <;> intro h <;> linarith
    rw [hmul, ← not_le]
    have hnot : ¬ (1 - α) * ((n : ℝ) + 1) ≤ ((n - c : ℕ) : ℝ) ↔ ¬ k ≤ n - c := by
      rw [hk_ceil]
    rw [hnot]
    omega
  rw [h_gt_iff]
  by_cases hk0 : k = 0
  · have hα_eq1 : α = 1 := by
      have hle0 : (1 - α) * ((n : ℝ) + 1) ≤ 0 := by
        have := (Nat.ceil_le (a := (1 - α) * ((n : ℝ) + 1)) (n := 0)).mp (by omega)
        simpa using this
      have h1a : 1 - α ≤ 0 := nonpos_of_mul_nonpos_left hle0 (by positivity)
      linarith
    have hc_le : c ≤ n := by
      simpa using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ S y x ≤ s j)
    simp only [hk0, Nat.sub_zero, calScoreOrderStat_zero, EReal.coe_ne_bot, le_bot_iff,
      iff_false, not_le]
    omega
  · by_cases hkn : k ≤ n
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [calScoreOrderStat_eq_coe s hk1 hkn, EReal.coe_le_coe_iff]
      exact card_filter_lt_iff_le_orderStat s hk1 hkn (S y x)
    · have hnk : n < k := lt_of_not_ge hkn
      rw [calScoreOrderStat_of_lt s hnk]
      have hsub : n + 1 - k = 0 := by omega
      simp [hsub]

/-- Real-valued order-statistic representation of the full-calibrated conformal prediction set
when `1 ≤ ⌈(1 - α) * (n + 1)⌉₊ ≤ n`. -/
theorem conformalPredSet_fullCalibratedPValue_eq_setOf_le_real {n : ℕ} {𝒳 𝒴 : Type*}
    (S : 𝒴 → 𝒳 → ℝ) (Xcal : Fin n → 𝒳) (Ycal : Fin n → 𝒴) (x : 𝒳)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hk1 : 1 ≤ ⌈(1 - α) * ((n : ℝ) + 1)⌉₊)
    (hk2 : ⌈(1 - α) * ((n : ℝ) + 1)⌉₊ ≤ n) :
    conformalPredSet (fullCalibratedPValue S Xcal Ycal x) α =
      {y : 𝒴 | S y x ≤ calScoreOrderStatReal (fun j ↦ S (Ycal j) (Xcal j))
        ⌈(1 - α) * ((n : ℝ) + 1)⌉₊} := by
  rw [conformalPredSet_fullCalibratedPValue_eq_setOf_le S Xcal Ycal x hα0 hα1,
    calScoreOrderStat_eq_coe _ hk1 hk2]
  ext y
  simp

end ConformalPValues


/-! ### 3. Adjusted p-value threshold equivalence, monotonicity, and super-uniformity -/

section AdjustedPValues

/-- Helper: if `t ↦ conformalPredSet p t` takes values in a finite image of `p`, then
`IsRightContInformativeAt ℐ p` holds. -/
theorem isRightContInformativeAt_of_finite_range {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hfin : (Set.range p).Finite) : IsRightContInformativeAt ℐ p := by
  classical
  intro α _
  let S : Set ℝ := {r ∈ Set.range p | α < r}
  have hSfin : S.Finite := hfin.subset fun _ hr ↦ hr.1
  by_cases hne : S.Nonempty
  · let δ : ℝ := hSfin.toFinset.min' (by simpa [S] using hne)
    have hδ_mem : δ ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have hα_lt_δ : α < δ := hδ_mem.2
    have hconst : ∀ t ∈ Set.Ico α δ, conformalPredSet p t = conformalPredSet p α := by
      intro t ht
      ext y
      simp only [mem_conformalPredSet_iff]
      constructor
      · intro hty
        exact lt_of_le_of_lt ht.1 hty
      · intro hay
        have hδ_le : δ ≤ p y :=
          Finset.min'_le _ _ (hSfin.mem_toFinset.mpr ⟨⟨y, rfl⟩, hay⟩)
        exact lt_of_lt_of_le ht.2 hδ_le
    refine (continuousWithinAt_const
      (b := if conformalPredSet p α ∈ ℐ then (1 : ℝ) else 0)).congr_of_eventuallyEq_of_mem ?_
      (le_rfl : α ∈ Set.Ici α)
    filter_upwards [Ico_mem_nhdsGE hα_lt_δ] with t ht
    rw [hconst t ht]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hconst : ∀ t ∈ Set.Ici α, conformalPredSet p t = ∅ := by
      intro t ht
      ext y
      simp only [mem_conformalPredSet_iff, Set.mem_empty_iff_false, iff_false, not_lt]
      have hay : p y ≤ α := by
        by_contra hlt
        push Not at hlt
        have : p y ∈ S := ⟨⟨y, rfl⟩, hlt⟩
        rw [hne] at this
        exact this
      exact hay.trans ht
    have hα_eq : conformalPredSet p α = ∅ := hconst α le_rfl
    refine (continuousWithinAt_const
      (b := if conformalPredSet p α ∈ ℐ then (1 : ℝ) else 0)).congr_of_eventuallyEq_of_mem ?_
      (le_rfl : α ∈ Set.Ici α)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hconst t ht, hα_eq]

/-- On any finite label space `𝒴` (e.g. classification), `conformalPredSet p t` is locally
constant from the right, so `IsRightContInformativeAt ℐ p` holds unconditionally. -/
theorem isRightContInformativeAt_of_finite {𝒴 : Type*} [Finite 𝒴] (ℐ : Set (Set 𝒴))
    (p : 𝒴 → ℝ) : IsRightContInformativeAt ℐ p :=
  isRightContInformativeAt_of_finite_range ℐ p (Set.finite_range p)


/-- Whenever `conformalPredSet p α ∈ ℐ ↔ q ≤ α` for all `α ∈ (0, 1]` and `q ∈ [0, 1]`,
`adjustedPValue ℐ p = q`. -/
theorem adjustedPValue_eq_of_iff_Ioc {𝒴 : Type*} {ℐ : Set (Set 𝒴)} {p : 𝒴 → ℝ}
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h_iff : ∀ α ∈ Set.Ioc (0 : ℝ) 1, conformalPredSet p α ∈ ℐ ↔ q ≤ α) :
    adjustedPValue ℐ p = q := by
  classical
  by_cases hq_zero : q = 0
  · have hmem : ∀ α ∈ Set.Ioc (0 : ℝ) 1, conformalPredSet p α ∈ ℐ :=
      fun α hα ↦ (h_iff α hα).mpr (hq_zero ▸ hα.1.le)
    have hne : ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty :=
      ⟨1, ⟨zero_lt_one, le_rfl⟩, hmem 1 ⟨zero_lt_one, le_rfl⟩⟩
    rw [adjustedPValue_def]
    split_ifs
    rw [hq_zero]
    refine le_antisymm ?_ (le_csInf hne fun _ hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min ε 1
    have hδ_Ioc : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right ε 1⟩
    have hδ_mem : δ ∈ {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} :=
      ⟨hδ_Ioc, hmem δ hδ_Ioc⟩
    exact (csInf_le ⟨0, fun _ hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le⟩ hδ_mem).trans
      (by linarith [min_le_left ε 1])
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    have hq_Ioc : q ∈ Set.Ioc (0 : ℝ) 1 := ⟨hq_pos, hq1⟩
    have hne : ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty :=
      ⟨q, hq_Ioc, (h_iff q hq_Ioc).mpr le_rfl⟩
    rw [adjustedPValue_def]
    split_ifs
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le⟩
        ⟨hq_Ioc, (h_iff q hq_Ioc).mpr le_rfl⟩
    · refine le_csInf hne fun α hα ↦ ?_
      have hα' := Set.mem_ofPred_eq.mp hα
      exact (h_iff α hα'.1).mp hα'.2

/-- If `∅ ∈ ℐ`, then `adjustedPValue ℐ 0 = 0`. -/
theorem adjustedPValue_zero_of_empty_mem {𝒴 : Type*} {ℐ : Set (Set 𝒴)} (h0 : ∅ ∈ ℐ) :
    adjustedPValue ℐ (fun _ ↦ 0) = 0 := by
  refine adjustedPValue_eq_of_iff_Ioc le_rfl zero_le_one fun α hα ↦ ?_
  have hem : conformalPredSet (fun _ : 𝒴 ↦ (0 : ℝ)) α = ∅ := by
    ext y
    simp [mem_conformalPredSet_iff, hα.1.le]
  simpa [hem, hα.1.le] using h0

private theorem inf_mem_of_rightCont {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hrc : IsRightContInformativeAt ℐ p)
    (hne : ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty)
    (hq_pos : 0 < sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}) :
    sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} ∈
      {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} := by
  classical
  let S := {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}
  let q := sInf S
  have hq_le1 : q ≤ 1 := by
    obtain ⟨α, hα⟩ := hne
    have hα' := Set.mem_ofPred_eq.mp hα
    exact (csInf_le ⟨0, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.1.le⟩ hα).trans hα'.1.2
  have hq_Ioc : q ∈ Set.Ioc (0 : ℝ) 1 := ⟨hq_pos, hq_le1⟩
  refine ⟨hq_Ioc, ?_⟩
  by_contra hnot
  let f : ℝ → ℝ := fun t ↦ if conformalPredSet p t ∈ ℐ then 1 else 0
  have hcont : ContinuousWithinAt f (Set.Ici q) q := hrc q hq_Ioc
  have hnot' : conformalPredSet p q ∉ ℐ := hnot
  have hfq : f q = 0 := by simp [f, hnot']
  have hmem_nhds : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (f q) := by
    rw [hfq]
    exact Iio_mem_nhds (by norm_num)
  have hpre : f ⁻¹' Set.Iio (1 / 2 : ℝ) ∈ 𝓝[Set.Ici q] q := hcont hmem_nhds
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨ε, hε_pos, hε_sub⟩ := hpre
  obtain ⟨α, hα_mem, hα_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right q hε_pos)
  have hα_mem' := Set.mem_ofPred_eq.mp hα_mem
  have hq_le_α : q ≤ α := csInf_le ⟨0, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.1.le⟩ hα_mem
  have hdist : dist α q < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq_le_α)]
    linarith
  have hα_in : α ∈ f ⁻¹' Set.Iio (1 / 2 : ℝ) := hε_sub ⟨hdist, hq_le_α⟩
  have hfα : f α = 1 := by simp [f, hα_mem'.2]
  simp only [Set.mem_preimage, Set.mem_Iio, hfα] at hα_in
  norm_num at hα_in

/-- When the feasible set `{α ∈ (0, 1] | conformalPredSet p α ∈ ℐ}` is nonempty,
`0 < adjustedPValue`, and `IsRightContInformativeAt ℐ p` holds, the infimum defining
`adjustedPValue` is attained as a minimum (`IsLeast`). -/
theorem isLeast_adjustedPValue {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hrc : IsRightContInformativeAt ℐ p)
    (hne : ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty)
    (hq_pos : 0 < adjustedPValue ℐ p) :
    IsLeast {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} (adjustedPValue ℐ p) := by
  classical
  have hq_eq : adjustedPValue ℐ p = sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} := by
    rw [adjustedPValue_def]
    split_ifs
    rfl
  rw [hq_eq] at hq_pos ⊢
  exact ⟨inf_mem_of_rightCont ℐ p hrc hne hq_pos,
    fun _ hα ↦ csInf_le ⟨0, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.1.le⟩ hα⟩

/-- Threshold characterization for `t ∈ (0, 1)` when `conformalPredSet p · ∈ ℐ` is upward-closed
and right-continuous. -/
theorem adjustedPValue_le_iff_of_upward {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hup : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioc (0 : ℝ) 1 → t₂ ∈ Set.Ioc (0 : ℝ) 1 → t₁ ≤ t₂ →
      conformalPredSet p t₁ ∈ ℐ → conformalPredSet p t₂ ∈ ℐ)
    (hrc : IsRightContInformativeAt ℐ p) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    adjustedPValue ℐ p ≤ t ↔ conformalPredSet p t ∈ ℐ := by
  classical
  constructor
  · intro hle
    have hne : ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty := by
      by_contra hem
      rw [adjustedPValue_def] at hle
      split_ifs at hle
      linarith
    by_cases hq0 : adjustedPValue ℐ p = 0
    · have hs : sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} = 0 := by
        rw [adjustedPValue_def] at hq0
        split_ifs at hq0
        exact hq0
      obtain ⟨β, hβ, hβ_lt⟩ := exists_lt_of_csInf_lt hne (by linarith :
        sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ} < t)
      have hβ' := Set.mem_ofPred_eq.mp hβ
      exact hup hβ'.1 ⟨ht0, ht1.le⟩ hβ_lt.le hβ'.2
    · have hq_pos : 0 < adjustedPValue ℐ p :=
        lt_of_le_of_ne (adjustedPValue_nonneg ℐ p) (Ne.symm hq0)
      have hleast := isLeast_adjustedPValue ℐ p hrc hne hq_pos
      exact hup hleast.1.1 ⟨ht0, ht1.le⟩ hle hleast.1.2
  · intro ht_mem
    have hne : ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty :=
      ⟨t, ⟨ht0, ht1.le⟩, ht_mem⟩
    rw [adjustedPValue_def]
    split_ifs
    exact csInf_le ⟨0, fun _ hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le⟩ ⟨⟨ht0, ht1.le⟩, ht_mem⟩

/-- Threshold characterization on `t ∈ (0, 1)` when `IsDownwardClosed ℐ` and
`IsRightContInformativeAt ℐ p` hold. -/
theorem adjustedPValue_le_iff {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hdown : IsDownwardClosed ℐ) (hrc : IsRightContInformativeAt ℐ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    adjustedPValue ℐ p ≤ t ↔ conformalPredSet p t ∈ ℐ :=
  adjustedPValue_le_iff_of_upward ℐ p
    (fun _ _ _ _ hle hmem ↦ hdown (conformalPredSet_anti_level p hle) hmem) hrc ht0 ht1

/-- Threshold characterization on `t ∈ (0, 1]` when `IsDownwardClosed ℐ`, `∅ ∈ ℐ`, and
`∀ y, p y ≤ 1`. -/
theorem adjustedPValue_le_iff_Ioc {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hdown : IsDownwardClosed ℐ) (hrc : IsRightContInformativeAt ℐ p)
    (hempty : ∅ ∈ ℐ) (hp1 : ∀ y, p y ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    adjustedPValue ℐ p ≤ t ↔ conformalPredSet p t ∈ ℐ := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have hmem1 : conformalPredSet p 1 ∈ ℐ := by
      have hem : conformalPredSet p 1 = ∅ := by
        ext y
        simp [mem_conformalPredSet_iff, hp1 y]
      simpa [hem] using hempty
    exact ⟨fun _ ↦ hmem1, fun _ ↦ adjustedPValue_le_one ℐ p⟩
  · exact adjustedPValue_le_iff ℐ p hdown hrc ht0 hlt

/-- Interval-downward-closed variant of `adjustedPValue_le_iff` for `t ∈ (0, 1)`. -/
theorem adjustedPValue_le_iff_of_interval {ℐ : Set (Set ℝ)} {p : ℝ → ℝ}
    (hdown : IsIntervalDownwardClosed ℐ) (hrc : IsRightContInformativeAt ℐ p)
    (hord : ∀ α ∈ Set.Ioc (0 : ℝ) 1, (conformalPredSet p α).OrdConnected)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    adjustedPValue ℐ p ≤ t ↔ conformalPredSet p t ∈ ℐ :=
  adjustedPValue_le_iff_of_upward ℐ p
    (fun _ _ ht₁ ht₂ hle hmem ↦ hdown (hord _ ht₁) (hord _ ht₂)
      (conformalPredSet_anti_level p hle) hmem) hrc ht0 ht1

/-- Interval-downward-closed variant of `adjustedPValue_le_iff_Ioc` for `t ∈ (0, 1]`. -/
theorem adjustedPValue_le_iff_Ioc_of_interval {ℐ : Set (Set ℝ)} {p : ℝ → ℝ}
    (hdown : IsIntervalDownwardClosed ℐ) (hrc : IsRightContInformativeAt ℐ p)
    (hord : ∀ α ∈ Set.Ioc (0 : ℝ) 1, (conformalPredSet p α).OrdConnected)
    (hempty : ∅ ∈ ℐ) (hp1 : ∀ y, p y ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    adjustedPValue ℐ p ≤ t ↔ conformalPredSet p t ∈ ℐ := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have hmem1 : conformalPredSet p 1 ∈ ℐ := by
      have hem : conformalPredSet p 1 = ∅ := by
        ext y
        simp [mem_conformalPredSet_iff, hp1 y]
      simpa [hem] using hempty
    exact ⟨fun _ ↦ hmem1, fun _ ↦ adjustedPValue_le_one ℐ p⟩
  · exact adjustedPValue_le_iff_of_interval hdown hrc hord ht0 hlt

/-- Monotonicity of `adjustedPValue ℐ`: `adjustedPValue ℐ p ≤ adjustedPValue ℐ p'` whenever
`conformalPredSet p' α ∈ ℐ → conformalPredSet p α ∈ ℐ` on `(0, 1]`. -/
theorem adjustedPValue_mono {𝒴 : Type*} (ℐ : Set (Set 𝒴)) {p p' : 𝒴 → ℝ}
    (h : ∀ α ∈ Set.Ioc (0 : ℝ) 1, conformalPredSet p' α ∈ ℐ → conformalPredSet p α ∈ ℐ) :
    adjustedPValue ℐ p ≤ adjustedPValue ℐ p' := by
  classical
  rw [adjustedPValue_def, adjustedPValue_def]
  split_ifs with hne hne' hne'
  · exact csInf_le_csInf ⟨0, fun _ hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le⟩ hne'
      fun α hα ↦ ⟨(Set.mem_ofPred_eq.mp hα).1,
        h α (Set.mem_ofPred_eq.mp hα).1 (Set.mem_ofPred_eq.mp hα).2⟩
  · obtain ⟨α, hα⟩ := hne
    have hα' := Set.mem_ofPred_eq.mp hα
    exact (csInf_le ⟨0, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.1.le⟩ hα).trans hα'.1.2
  · exfalso
    obtain ⟨α, hα⟩ := hne'
    have hα' := Set.mem_ofPred_eq.mp hα
    exact hne ⟨α, hα'.1, h α hα'.1 hα'.2⟩
  · exact le_rfl

/-- Under `IsDownwardClosed ℐ`, `adjustedPValue ℐ` is monotone in the `p`-value function. -/
theorem adjustedPValue_mono_of_downward {𝒴 : Type*} {ℐ : Set (Set 𝒴)} (hdown : IsDownwardClosed ℐ)
    {p p' : 𝒴 → ℝ} (hp : ∀ y, p y ≤ p' y) :
    adjustedPValue ℐ p ≤ adjustedPValue ℐ p' :=
  adjustedPValue_mono ℐ fun α _ hmem ↦ hdown (conformalPredSet_mono_pvalues hp α) hmem

/-- Under `IsIntervalDownwardClosed ℐ`, `adjustedPValue ℐ` is monotone on `p`-values whose
conformal prediction sets are `OrdConnected` on `(0, 1]`. -/
theorem adjustedPValue_mono_of_intervalDownward {ℐ : Set (Set ℝ)}
    (hdown : IsIntervalDownwardClosed ℐ) {p p' : ℝ → ℝ}
    (hord : ∀ α ∈ Set.Ioc (0 : ℝ) 1, (conformalPredSet p α).OrdConnected)
    (hord' : ∀ α ∈ Set.Ioc (0 : ℝ) 1, (conformalPredSet p' α).OrdConnected)
    (hp : ∀ y, p y ≤ p' y) :
    adjustedPValue ℐ p ≤ adjustedPValue ℐ p' :=
  adjustedPValue_mono ℐ fun α hα hmem ↦
    hdown (hord' α hα) (hord α hα) (conformalPredSet_mono_pvalues hp α) hmem

/-- Under `Y ω ∉ ⋃₀ ℐ`, `adjustedPValue ℐ (p · ω) ≤ α` implies `p (Y ω) ω ≤ α`, yielding null
super-uniformity for `α ∈ (0, 1)`. -/
theorem measureReal_adjustedPValue_le_of_notMem_sUnion {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℐ : Set (Set 𝒴)) (p : 𝒴 → Ω → ℝ) (Y : Ω → 𝒴)
    (hdown : IsDownwardClosed ℐ) (hrc : ∀ ω, IsRightContInformativeAt ℐ (fun y ↦ p y ω))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsup : μ.real {ω | p (Y ω) ω ≤ α} ≤ α) :
    μ.real {ω | adjustedPValue ℐ (fun y ↦ p y ω) ≤ α ∧ Y ω ∉ ⋃₀ ℐ} ≤ α := by
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans hsup
  intro ω ⟨hq, hnot⟩
  have hmem : conformalPredSet (fun y ↦ p y ω) α ∈ ℐ :=
    (adjustedPValue_le_iff ℐ (fun y ↦ p y ω) hdown (hrc ω) hα0 hα1).mp hq
  by_contra hlt
  have hlt' : α < p (Y ω) ω := lt_of_not_ge hlt
  exact hnot (Set.mem_sUnion.mpr ⟨conformalPredSet (fun y ↦ p y ω) α, hmem, hlt'⟩)

/-- Explicit formula for excluding a single value `y₀` (`ℐ = {C | y₀ ∉ C}`):
`adjustedPValue {C | y₀ ∉ C} p = p y₀` whenever `p y₀ ∈ [0, 1]`. -/
theorem adjustedPValue_excludeOne {𝒴 : Type*} (y₀ : 𝒴) {p : 𝒴 → ℝ}
    (hp0 : 0 ≤ p y₀) (hp1 : p y₀ ≤ 1) :
    adjustedPValue {C : Set 𝒴 | y₀ ∉ C} p = p y₀ := by
  refine adjustedPValue_eq_of_iff_Ioc hp0 hp1 fun α _ ↦ ?_
  simp [mem_conformalPredSet_iff]

end AdjustedPValues


/-! ### 4. Informative FDR dominance, InfoSP informativeness, and iterative BH -/

section SelectiveProcedures

/-- For any `ℐ`-informative selective prediction set procedure `R`,
`informativeFDP ℐ R.sel Y ≤ selectiveFCP R Y`. -/
theorem informativeFDP_le_selectiveFCP {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴))
    (R : SelectivePredSet ι 𝒴) (hR : R.IsInformative ℐ) (Y : ι → 𝒴) :
    informativeFDP ℐ R.sel Y ≤ selectiveFCP R Y := by
  classical
  rw [informativeFDP_def, selectiveFCP_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun hmem ↦ hi.2 ?_⟩
  exact Set.mem_sUnion.mpr ⟨R.pred i, hR i hi.1, hmem⟩

/-- Integrated comparison between informative FDR and selective FCR: for any a.s. `ℐ`-informative
selective prediction set procedure `R`,
`informativeFDR μ ℐ (fun ω ↦ (R ω).sel) Y ≤ selectiveFCR μ R Y`. -/
theorem informativeFDR_le_selectiveFCR {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ℐ : Set (Set 𝒴)) (R : Ω → SelectivePredSet ι 𝒴) (Y : Ω → ι → 𝒴)
    (hR : ∀ᵐ ω ∂μ, (R ω).IsInformative ℐ)
    (hintFDP : Integrable (fun ω ↦ informativeFDP ℐ (R ω).sel (Y ω)) μ)
    (hintFCP : Integrable (fun ω ↦ selectiveFCP (R ω) (Y ω)) μ) :
    informativeFDR μ ℐ (fun ω ↦ (R ω).sel) Y ≤ selectiveFCR μ R Y := by
  rw [informativeFDR_def, selectiveFCR_def]
  refine integral_mono_ae hintFDP hintFCP ?_
  filter_upwards [hR] with ω hω
  exact informativeFDP_le_selectiveFCP ℐ (R ω) hω (Y ω)


private theorem div_lt_one_of_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k n : ℕ}
    (hk_pos : 0 < k) (hk_le : k ≤ n) :
    α * (k : ℝ) / (n : ℝ) < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos hk_le)
  have hle : (k : ℝ) ≤ n := Nat.cast_le.mpr hk_le
  rw [div_lt_one hn_pos]
  calc α * (k : ℝ) ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_left hle hα0.le
    _ < 1 * (n : ℝ) := mul_lt_mul_of_pos_right hα1 hn_pos
    _ = n := one_mul _

/-- `infoSPProc ℐ p α` is `ℐ`-informative whenever `0 < α < 1`, `IsDownwardClosed ℐ`, and
`IsRightContInformativeAt ℐ (p i)` for all `i`. -/
theorem infoSPProc_isInformative {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdown : IsDownwardClosed ℐ) (hrc : ∀ i, IsRightContInformativeAt ℐ (p i)) :
    (infoSPProc ℐ p α).IsInformative ℐ := by
  intro i hi
  rw [infoSPProc_sel, infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff] at hi
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcount_pos : 0 < bhCount α (fun j ↦ adjustedPValue ℐ (p j)) := hi.1
  have hcount_eq : #(infoSPSelection ℐ p α) = bhCount α (fun j ↦ adjustedPValue ℐ (p j)) :=
    card_bhRejectionSet hα0.le _
  have hthr_eq : infoSPThreshold ℐ p α =
      bhThreshold ι α (bhCount α (fun j ↦ adjustedPValue ℐ (p j))) := by
    rw [infoSPThreshold_def, hcount_eq, bhThreshold_def]
  have hthr_pos : 0 < infoSPThreshold ℐ p α := by
    rw [infoSPThreshold_def, hcount_eq]
    exact div_pos (mul_pos hα0 (Nat.cast_pos.mpr hcount_pos)) (Nat.cast_pos.mpr hcard_pos)
  have hthr_lt1 : infoSPThreshold ℐ p α < 1 := by
    rw [hthr_eq, bhThreshold_def]
    exact div_lt_one_of_mul_le hα0 hα1 hcount_pos (stepUpCount_le_card _ _)
  rw [infoSPProc_pred]
  refine (adjustedPValue_le_iff ℐ (p i) hdown (hrc i) hthr_pos hthr_lt1).mp ?_
  rw [hthr_eq]
  exact hi.2

/-- Interval-downward-closed variant of `infoSPProc_isInformative` for `α ∈ (0, 1]`. -/
theorem infoSPProc_isInformative_Ioc_of_interval {ι : Type*} [Fintype ι] (ℐ : Set (Set ℝ))
    (p : ι → ℝ → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdown : IsIntervalDownwardClosed ℐ) (hrc : ∀ i, IsRightContInformativeAt ℐ (p i))
    (hord : ∀ i, ∀ t ∈ Set.Ioc (0 : ℝ) 1, (conformalPredSet (p i) t).OrdConnected)
    (hempty : ∅ ∈ ℐ) (hp1 : ∀ i y, p i y ≤ 1) :
    (infoSPProc ℐ p α).IsInformative ℐ := by
  intro i hi
  rw [infoSPProc_sel, infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff] at hi
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcount_pos : 0 < bhCount α (fun j ↦ adjustedPValue ℐ (p j)) := hi.1
  have hcount_eq : #(infoSPSelection ℐ p α) = bhCount α (fun j ↦ adjustedPValue ℐ (p j)) :=
    card_bhRejectionSet hα0.le _
  have hthr_eq : infoSPThreshold ℐ p α =
      bhThreshold ι α (bhCount α (fun j ↦ adjustedPValue ℐ (p j))) := by
    rw [infoSPThreshold_def, hcount_eq, bhThreshold_def]
  have hthr_pos : 0 < infoSPThreshold ℐ p α := by
    rw [infoSPThreshold_def, hcount_eq]
    exact div_pos (mul_pos hα0 (Nat.cast_pos.mpr hcount_pos)) (Nat.cast_pos.mpr hcard_pos)
  have hthr_le1 : infoSPThreshold ℐ p α ≤ 1 := by
    rw [hthr_eq]
    exact bhThreshold_le_one ι hα1 (stepUpCount_le_card _ _)
  rw [infoSPProc_pred]
  refine (adjustedPValue_le_iff_Ioc_of_interval hdown (hrc i) (hord i) hempty (hp1 i)
    hthr_pos hthr_le1).mp ?_
  rw [hthr_eq]
  exact hi.2


/-- Classification post-processing can only decrease FCP. -/
theorem selectiveFCP_postProcessClassif_le {ι 𝒴 : Type*} (y₀ : ι → 𝒴)
    (R : SelectivePredSet ι 𝒴) (Y : ι → 𝒴) :
    selectiveFCP (postProcessClassif y₀ R) Y ≤ selectiveFCP R Y := by
  classical
  rw [selectiveFCP_def, selectiveFCP_def, postProcessClassif_sel]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Finset.card_le_card fun i hi ↦ ?_
  have hi' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi
  rw [postProcessClassif_pred] at hi'
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hi'.1, fun hmem ↦ hi'.2 ?_⟩
  split_ifs with hem
  · exfalso
    rw [hem] at hmem
    exact hmem
  · exact hmem

/-- Classification post-processing preserves `ℐ`-informativeness whenever singletons `{y₀ i}` lie
in `ℐ` whenever `R.pred i = ∅`. -/
theorem postProcessClassif_isInformative {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴)) (y₀ : ι → 𝒴)
    (R : SelectivePredSet ι 𝒴) (hR : R.IsInformative ℐ)
    (hsing : ∀ i ∈ R.sel, R.pred i = ∅ → {y₀ i} ∈ ℐ) :
    (postProcessClassif y₀ R).IsInformative ℐ := by
  classical
  intro i hi
  simp only [postProcessClassif_sel, postProcessClassif_pred] at hi ⊢
  split_ifs with hem
  · exact hsing i hi hem
  · exact hR i hi


/-- `iterativeBH` is antitone in the iteration step `t`. -/
theorem iterativeBH_antitone {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) : Antitone (iterativeBH ℐ p α) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  classical
  rw [iterativeBH_succ, iterativeBHStep_def]
  exact @Finset.filter_subset _ _ (Classical.decPred _) _

/-- Any fixed point of `iterativeBHStep` reached by `iterativeBH` (at step `#ι`) equals
`infoSPSelection ℐ p α`, provided `α ∈ (0, 1)`, `IsDownwardClosed ℐ`, and
`IsRightContInformativeAt ℐ (p i)` for all `i`. -/
theorem iterativeBH_eq_infoSPSelection {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdown : IsDownwardClosed ℐ) (hrc : ∀ i, IsRightContInformativeAt ℐ (p i)) :
    iterativeBH ℐ p α (Fintype.card ι) = infoSPSelection ℐ p α := by
  classical
  have hS_sup : ∀ t : ℕ, infoSPSelection ℐ p α ⊆ iterativeBH ℐ p α t := by
    intro t
    induction t with
    | zero => rw [iterativeBH_zero]; exact Finset.subset_univ _
    | succ t ih =>
      intro i hi
      rw [iterativeBH_succ, iterativeBHStep_def]
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨ih hi, ?_⟩
      have hi_bh : i ∈ bhRejectionSet α (fun j ↦ adjustedPValue ℐ (p j)) := hi
      rw [bhRejectionSet_def, mem_stepUpSet_iff] at hi_bh
      have hcount_eq : #(infoSPSelection ℐ p α) = bhCount α (fun j ↦ adjustedPValue ℐ (p j)) :=
        card_bhRejectionSet hα0.le _
      have hcard_le : #(infoSPSelection ℐ p α) ≤ #(iterativeBH ℐ p α t) := Finset.card_le_card ih
      have hpos1 : 0 < #(infoSPSelection ℐ p α) := hcount_eq ▸ hi_bh.1
      have hpos2 : 0 < #(iterativeBH ℐ p α t) := lt_of_lt_of_le hpos1 hcard_le
      have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      have hthr_pos : 0 < α * (#(iterativeBH ℐ p α t) : ℝ) / (Fintype.card ι : ℝ) :=
        div_pos (mul_pos hα0 (Nat.cast_pos.mpr hpos2)) (Nat.cast_pos.mpr hcard_pos)
      have hthr_lt1 : α * (#(iterativeBH ℐ p α t) : ℝ) / (Fintype.card ι : ℝ) < 1 :=
        div_lt_one_of_mul_le hα0 hα1 hpos2 (Finset.card_le_univ _)
      refine (adjustedPValue_le_iff ℐ (p i) hdown (hrc i) hthr_pos hthr_lt1).mp ?_
      refine hi_bh.2.trans ?_
      have hthr_eq : bhThreshold ι α (stepUpCount (bhThreshold ι α)
            fun j ↦ adjustedPValue ℐ (p j)) =
          α * (#(infoSPSelection ℐ p α) : ℝ) / (Fintype.card ι : ℝ) := by
        rw [bhThreshold_def, ← bhCount_def, ← hcount_eq]
      rw [hthr_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) hα0.le) (Nat.cast_nonneg _)
  have hfix : ∃ t ≤ Fintype.card ι, iterativeBH ℐ p α (t + 1) = iterativeBH ℐ p α t := by
    by_contra hnot
    push Not at hnot
    have hstrict : ∀ t ≤ Fintype.card ι, #(iterativeBH ℐ p α (t + 1)) + 1 ≤
        #(iterativeBH ℐ p α t) := by
      intro t ht
      have hsub := iterativeBH_antitone ℐ p α (Nat.le_succ t)
      have hne : iterativeBH ℐ p α (t + 1) ≠ iterativeBH ℐ p α t := hnot t ht
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hdrop : ∀ t ≤ Fintype.card ι + 1,
        #(iterativeBH ℐ p α t) + t ≤ Fintype.card ι := by
      intro t
      induction t with
      | zero => intro _; simp [iterativeBH_zero]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hstrict t (by omega)
        omega
    have := hdrop (Fintype.card ι + 1) le_rfl
    omega
  obtain ⟨t₀, ht₀_le, hfix_t₀⟩ := hfix
  have hconst : ∀ s ≥ t₀, iterativeBH ℐ p α s = iterativeBH ℐ p α t₀ := by
    intro s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, iterativeBH_succ, ih (Nat.le_add_right t₀ d), ← iterativeBH_succ]
      exact hfix_t₀
  have h_eq_t₀ : iterativeBH ℐ p α (Fintype.card ι) = iterativeBH ℐ p α t₀ :=
    hconst (Fintype.card ι) ht₀_le
  rw [h_eq_t₀]
  refine Finset.Subset.antisymm ?_ (hS_sup t₀)
  by_cases h0 : #(iterativeBH ℐ p α t₀) = 0
  · rw [Finset.card_eq_zero.mp h0]
    exact Finset.empty_subset _
  · have hpos : 0 < #(iterativeBH ℐ p α t₀) := Nat.pos_of_ne_zero h0
    have hcard_le_univ : #(iterativeBH ℐ p α t₀) ≤ Fintype.card ι := Finset.card_le_univ _
    have hcard_pos : 0 < Fintype.card ι := lt_of_lt_of_le hpos hcard_le_univ
    have hthr_pos : 0 < α * (#(iterativeBH ℐ p α t₀) : ℝ) / (Fintype.card ι : ℝ) :=
      div_pos (mul_pos hα0 (Nat.cast_pos.mpr hpos)) (Nat.cast_pos.mpr hcard_pos)
    have hthr_lt1 : α * (#(iterativeBH ℐ p α t₀) : ℝ) / (Fintype.card ι : ℝ) < 1 :=
      div_lt_one_of_mul_le hα0 hα1 hpos hcard_le_univ
    have hmem_all : ∀ i ∈ iterativeBH ℐ p α t₀,
        adjustedPValue ℐ (p i) ≤ bhThreshold ι α #(iterativeBH ℐ p α t₀) := by
      intro i hi
      rw [← hfix_t₀, iterativeBH_succ, iterativeBHStep_def] at hi
      have hi' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi
      rw [bhThreshold_def]
      exact (adjustedPValue_le_iff ℐ (p i) hdown (hrc i) hthr_pos hthr_lt1).mpr hi'.2
    have hcount_ge : #(iterativeBH ℐ p α t₀) ≤
        bhCount α (fun j ↦ adjustedPValue ℐ (p j)) := by
      rw [bhCount_def]
      refine le_stepUpCount_of_le_card_filter _ _ hpos hcard_le_univ ?_
      refine Finset.card_le_card fun i hi ↦ ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem_all i hi⟩
    intro i hi
    rw [infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff]
    refine ⟨lt_of_lt_of_le hpos hcount_ge, ?_⟩
    exact (hmem_all i hi).trans (monotone_bhThreshold ι hα0.le hcount_ge)

end SelectiveProcedures

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2` for `adjustedPValue`,
`infoSPSelection`, `infoSPProc_isInformative`, `iterativeBH_eq_infoSPSelection`, and
`informativeFDP_le_selectiveFCP`. -/
theorem infoSP_prelim_nonvacuous :
    let ℐ : Set (Set (Fin 2)) := {C | (0 : Fin 2) ∉ C}
    let p : Fin 2 → Fin 2 → ℝ := fun i y ↦
      if i = 0 then (if y = 0 then 1 / 5 else 4 / 5) else (if y = 0 then 3 / 5 else 4 / 5)
    let Y : Fin 2 → Fin 2 := fun _ ↦ 1
    Nontrivial (Fin 2) ∧
      adjustedPValue ℐ (p 0) = 1 / 5 ∧
      adjustedPValue ℐ (p 1) = 3 / 5 ∧
      infoSPSelection ℐ p (1 / 2) = {0} ∧
      iterativeBH ℐ p (1 / 2) 2 = {0} ∧
      (infoSPProc ℐ p (1 / 2)).IsInformative ℐ ∧
      informativeFDP ℐ (infoSPSelection ℐ p (1 / 2)) Y ≤
        selectiveFCP (infoSPProc ℐ p (1 / 2)) Y := by
  classical
  intro ℐ p Y
  have hdown : IsDownwardClosed ℐ := fun _ _ hsub hC h0 ↦ hC (hsub h0)
  have hrc : ∀ i, IsRightContInformativeAt ℐ (p i) :=
    fun i ↦ isRightContInformativeAt_of_finite ℐ (p i)
  have hq0 : adjustedPValue ℐ (p 0) = 1 / 5 := by
    have hp0 : 0 ≤ p 0 0 := by simp [p]
    have hp1 : p 0 0 ≤ 1 := by simp [p]; norm_num
    have heq := adjustedPValue_excludeOne (0 : Fin 2) hp0 hp1
    simpa [ℐ, p] using heq
  have hq1 : adjustedPValue ℐ (p 1) = 3 / 5 := by
    have hp0 : 0 ≤ p 1 0 := by simp [p]; norm_num
    have hp1 : p 1 0 ≤ 1 := by simp [p]; norm_num
    have heq := adjustedPValue_excludeOne (0 : Fin 2) hp0 hp1
    simpa [ℐ, p] using heq
  have hsel : infoSPSelection ℐ p (1 / 2) = {0} := by
    have hq_eq : (fun i ↦ adjustedPValue ℐ (p i)) =
        fun i : Fin 2 ↦ if i = 0 then 1 / 5 else 3 / 5 := by
      ext i
      fin_cases i
      · exact hq0
      · exact hq1
    rw [infoSPSelection_def, hq_eq]
    exact stepUpWitness_bhRejectionSet.2.2
  have hiter : iterativeBH ℐ p (1 / 2) 2 = {0} := by
    have h_eq := iterativeBH_eq_infoSPSelection ℐ p (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hdown hrc
    simp only [Fintype.card_fin] at h_eq
    rw [h_eq, hsel]
  have hinf : (infoSPProc ℐ p (1 / 2)).IsInformative ℐ :=
    infoSPProc_isInformative ℐ p (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hdown hrc
  have hfdp : informativeFDP ℐ (infoSPSelection ℐ p (1 / 2)) Y ≤
      selectiveFCP (infoSPProc ℐ p (1 / 2)) Y :=
    informativeFDP_le_selectiveFCP ℐ (infoSPProc ℐ p (1 / 2)) hinf Y
  exact ⟨inferInstance, hq0, hq1, hsel, hiter, hinf, hfdp⟩

end Witnesses


end Papers.arxiv_2403_12295
