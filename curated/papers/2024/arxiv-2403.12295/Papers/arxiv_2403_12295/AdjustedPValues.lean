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

public import Papers.arxiv_2403_12295.ConformalSets

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Explicit Adjusted $p$-Value Formulas for Classification, Regression, and Localization

Formalizes Section 7 (`\label{sec:qicomput}`) and Remark 2.3 (`\label{rem:asaf}`) of Gazin,
Heller, Marandon, and Roquain, *Selecting informative conformal prediction sets with false coverage
rate control* (`arXiv:2403.12295v2`, `GHRM24_Rev.tex`), computing
explicit $\mathcal{I}$-adjusted $p$-values for intersection families, finite/arbitrary exclusion
sets, classification cardinality bounds, locally weighted regression scores, CQR scores,
interval-exclusion criteria, length-restricted intervals, and signal localization.

## Main declarations

- `adjustedPValue_inter`, `adjustedPValue_excludeFinset`,
  `adjustedPValue_nontrivialClassif`, `adjustedPValue_cardLeClassif`,
  `adjustedPValue_excludeSet`
- `locallyWeightedScore`, `cqrScore`
- `adjustedPValue_excludeIcc_locallyWeighted`, `adjustedPValue_excludeIcc_cqr`
- `adjustedPValue_length_locallyWeighted`, `adjustedPValue_length_cqr`
- `adjustedPValue_localizing`

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{ex:classif2}`, `\label{ex:combine}`, `\label{sec:qicomput}`:
  `adjustedPValue_inter`, `adjustedPValue_excludeFinset`, `adjustedPValue_nontrivialClassif`,
  `adjustedPValue_cardLeClassif`, `adjustedPValue_excludeSet`.
- `\label{ex:regression2}`, `\label{sec:qicomput}`, `\eqref{equqiband}`:
  `locallyWeightedScore`, `cqrScore`, `adjustedPValue_excludeIcc_locallyWeighted`,
  `adjustedPValue_excludeIcc_cqr`, `adjustedPValue_length_locallyWeighted`,
  `adjustedPValue_length_cqr`.
- `\label{rem:asaf}`: `adjustedPValue_localizing`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-- Combining two informative criteria `ℐ₁ ∩ ℐ₂`: when both `conformalPredSet p · ∈ ℐ₁` and
`conformalPredSet p · ∈ ℐ₂` are upward-closed on `(0, 1]` and right-continuous,
`adjustedPValue (ℐ₁ ∩ ℐ₂) p = max (adjustedPValue ℐ₁ p) (adjustedPValue ℐ₂ p)`. -/
theorem adjustedPValue_inter {𝒴 : Type*} (ℐ₁ ℐ₂ : Set (Set 𝒴)) (p : 𝒴 → ℝ)
    (hup₁ : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioc (0 : ℝ) 1 → t₂ ∈ Set.Ioc (0 : ℝ) 1 → t₁ ≤ t₂ →
      conformalPredSet p t₁ ∈ ℐ₁ → conformalPredSet p t₂ ∈ ℐ₁)
    (hup₂ : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioc (0 : ℝ) 1 → t₂ ∈ Set.Ioc (0 : ℝ) 1 → t₁ ≤ t₂ →
      conformalPredSet p t₁ ∈ ℐ₂ → conformalPredSet p t₂ ∈ ℐ₂)
    (hrc₁ : IsRightContInformativeAt ℐ₁ p)
    (hrc₂ : IsRightContInformativeAt ℐ₂ p)
    (hrc₁₂ : IsRightContInformativeAt (ℐ₁ ∩ ℐ₂) p) :
    adjustedPValue (ℐ₁ ∩ ℐ₂) p = max (adjustedPValue ℐ₁ p) (adjustedPValue ℐ₂ p) := by
  have hge_sub : ∀ {𝒥₁ 𝒥₂ : Set (Set 𝒴)}, 𝒥₁ ⊆ 𝒥₂ →
      adjustedPValue 𝒥₂ p ≤ adjustedPValue 𝒥₁ p := by
    intro 𝒥₁ 𝒥₂ hsub
    classical
    rw [adjustedPValue_def, adjustedPValue_def]
    split_ifs with hne₂ hne₁ hne₁
    · exact csInf_le_csInf ⟨0, fun _ hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le⟩ hne₁
        fun α hα ↦ ⟨(Set.mem_ofPred_eq.mp hα).1, hsub (Set.mem_ofPred_eq.mp hα).2⟩
    · obtain ⟨α, hα⟩ := hne₂
      have hα' := Set.mem_ofPred_eq.mp hα
      exact (csInf_le ⟨0, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.1.le⟩ hα).trans hα'.1.2
    · exfalso
      obtain ⟨α, hα⟩ := hne₁
      have hα' := Set.mem_ofPred_eq.mp hα
      exact hne₂ ⟨α, hα'.1, hsub hα'.2⟩
    · exact le_rfl
  have hge₁ : adjustedPValue ℐ₁ p ≤ adjustedPValue (ℐ₁ ∩ ℐ₂) p :=
    hge_sub Set.inter_subset_left
  have hge₂ : adjustedPValue ℐ₂ p ≤ adjustedPValue (ℐ₁ ∩ ℐ₂) p :=
    hge_sub Set.inter_subset_right
  refine le_antisymm ?_ (max_le hge₁ hge₂)
  set m := max (adjustedPValue ℐ₁ p) (adjustedPValue ℐ₂ p)
  by_cases hm1 : m = 1
  · exact (adjustedPValue_le_one _ _).trans hm1.ge
  have hm_lt1 : m < 1 := lt_of_le_of_ne
    (max_le (adjustedPValue_le_one ℐ₁ p) (adjustedPValue_le_one ℐ₂ p)) hm1
  have hmem₁₂ : ∀ t ∈ Set.Ioo m 1, conformalPredSet p t ∈ ℐ₁ ∩ ℐ₂ := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt
      (le_max_of_le_left (adjustedPValue_nonneg ℐ₁ p)) ht.1
    have h₁ : conformalPredSet p t ∈ ℐ₁ :=
      (adjustedPValue_le_iff_of_upward ℐ₁ p hup₁ hrc₁ ht0 ht.2).mp
        ((le_max_left _ _).trans ht.1.le)
    have h₂ : conformalPredSet p t ∈ ℐ₂ :=
      (adjustedPValue_le_iff_of_upward ℐ₂ p hup₂ hrc₂ ht0 ht.2).mp
        ((le_max_right _ _).trans ht.1.le)
    exact ⟨h₁, h₂⟩
  have hup₁₂ : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ioc (0 : ℝ) 1 → t₂ ∈ Set.Ioc (0 : ℝ) 1 → t₁ ≤ t₂ →
      conformalPredSet p t₁ ∈ ℐ₁ ∩ ℐ₂ → conformalPredSet p t₂ ∈ ℐ₁ ∩ ℐ₂ :=
    fun _ _ ht₁ ht₂ hle h ↦ ⟨hup₁ ht₁ ht₂ hle h.1, hup₂ ht₁ ht₂ hle h.2⟩
  have hle_t : ∀ t ∈ Set.Ioo m 1, adjustedPValue (ℐ₁ ∩ ℐ₂) p ≤ t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt
      (le_max_of_le_left (adjustedPValue_nonneg ℐ₁ p)) ht.1
    exact (adjustedPValue_le_iff_of_upward (ℐ₁ ∩ ℐ₂) p hup₁₂ hrc₁₂ ht0 ht.2).mpr
      (hmem₁₂ t ht)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t := min (m + ε) ((m + 1) / 2)
  have hm_lt_t : m < t := lt_min (lt_add_of_pos_right m hε) (by linarith)
  have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by linarith)
  exact (hle_t t ⟨hm_lt_t, ht_lt1⟩).trans (min_le_left _ _)

/-- Explicit formula for excluding a nonempty finite set `S : Finset 𝒴` of null labels:
`adjustedPValue {C | Disjoint (S : Set 𝒴) C} p = S.sup' hS p` whenever `∀ y ∈ S, p y ∈ [0, 1]`. -/
theorem adjustedPValue_excludeFinset {𝒴 : Type*} {S : Finset 𝒴} (hS : S.Nonempty)
    {p : 𝒴 → ℝ} (hp : ∀ y ∈ S, p y ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue {C : Set 𝒴 | Disjoint (S : Set 𝒴) C} p = S.sup' hS p := by
  classical
  set M : ℝ := S.sup' hS p
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_sup' hS p
  have hM0 : 0 ≤ M := by rw [show M = S.sup' hS p from rfl, hy₀_eq]; exact (hp y₀ hy₀).1
  have hM1 : M ≤ 1 := by rw [show M = S.sup' hS p from rfl, hy₀_eq]; exact (hp y₀ hy₀).2
  refine adjustedPValue_eq_of_iff_Ioc hM0 hM1 fun α _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, mem_conformalPredSet_iff,
    not_lt]
  exact ⟨fun h ↦ Finset.sup'_le hS p h, fun hM y hy ↦ (Finset.le_sup' p hy).trans hM⟩

/-- Explicit formula for non-trivial classification (`ℐ = {C | C ≠ Set.univ}`, i.e.
`∃ y, y ∉ C`): `adjustedPValue ℐ p = Finset.univ.inf' Finset.univ_nonempty p` whenever
`∀ y, p y ∈ [0, 1]`. -/
theorem adjustedPValue_nontrivialClassif {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : 𝒴 → ℝ} (hp : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue {C : Set 𝒴 | C ≠ Set.univ} p =
      Finset.univ.inf' Finset.univ_nonempty p := by
  classical
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  obtain ⟨y₀, _, hy₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hm0 : 0 ≤ m := by
    rw [show m = Finset.univ.inf' Finset.univ_nonempty p from rfl, hy₀_eq]
    exact (hp y₀).1
  have hm1 : m ≤ 1 := by
    rw [show m = Finset.univ.inf' Finset.univ_nonempty p from rfl, hy₀_eq]
    exact (hp y₀).2
  refine adjustedPValue_eq_of_iff_Ioc hm0 hm1 fun α _ ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq, Set.eq_univ_iff_forall, not_forall,
    mem_conformalPredSet_iff, not_lt]
  refine ⟨fun ⟨y, hy⟩ ↦ (Finset.inf'_le p (Finset.mem_univ y)).trans hy, fun hm ↦ ⟨y₀, ?_⟩⟩
  rw [← hy₀_eq]
  exact hm

/-- Explicit formula for classification cardinality constraint `ℐ = {C | C.ncard ≤ k}` on a
finite label space of size `K` with `k < K`: `adjustedPValue ℐ p` equals
`p (Tuple.sort p ⟨K - 1 - k, _⟩)` (the `(K - k)`-th smallest `p`-value). -/
theorem adjustedPValue_cardLeClassif {K : ℕ} (p : Fin K → ℝ) (hp : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : k < K) :
    adjustedPValue {C : Set (Fin K) | C.ncard ≤ k} p =
      p (Tuple.sort p ⟨K - 1 - k, by omega⟩) := by
  classical
  let idx : Fin K := ⟨K - 1 - k, by omega⟩
  refine adjustedPValue_eq_of_iff_Ioc (hp _).1 (hp _).2 fun α _ ↦ ?_
  have hcoe : (conformalFinPredSet p α : Set (Fin K)) = conformalPredSet p α :=
    coe_conformalFinPredSet p α
  rw [Set.mem_ofPred_eq, ← hcoe, Set.ncard_coe_finset]
  have hsum : #(Finset.univ.filter fun y : Fin K ↦ α < p y) +
      #(Finset.univ.filter fun y : Fin K ↦ p y ≤ α) = K := by
    have hdisj : Disjoint (Finset.univ.filter fun y : Fin K ↦ α < p y)
        (Finset.univ.filter fun y : Fin K ↦ p y ≤ α) := by
      rw [Finset.disjoint_filter]
      intro y _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun y : Fin K ↦ α < p y) ∪
        (Finset.univ.filter fun y : Fin K ↦ p y ≤ α) = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge α (p y)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hperm : #(Finset.univ.filter fun y : Fin K ↦ p y ≤ α) =
      #(Finset.univ.filter fun y : Fin K ↦ (p ∘ Tuple.sort p) y ≤ α) := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp (Tuple.sort p) fun y ↦ if p y ≤ α then (1 : ℕ) else 0).symm
  have hle_iff : K - 1 - k < #(Finset.univ.filter fun y : Fin K ↦ p y ≤ α) ↔
      (p ∘ Tuple.sort p) idx ≤ α := by
    rw [hperm]
    exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort p) (j := idx) (a := α)
  have hfin_eq : #(conformalFinPredSet p α) = #(Finset.univ.filter fun y : Fin K ↦ α < p y) := by
    rw [conformalFinPredSet_def]
  rw [hfin_eq]
  constructor
  · intro hcard
    exact hle_iff.mp (by omega)
  · intro hq_le
    have hlt := hle_iff.mpr hq_le
    omega

/-- General exclusion formula: for `ℐ = {C | Disjoint 𝒴₀ C}` with `𝒴₀.Nonempty`
and `∀ y ∈ 𝒴₀, p y ∈ [0, 1]`, `adjustedPValue {C | Disjoint 𝒴₀ C} p = sSup (p '' 𝒴₀)`. -/
theorem adjustedPValue_excludeSet {𝒴 : Type*} {𝒴₀ : Set 𝒴} (h𝒴₀ : 𝒴₀.Nonempty)
    {p : 𝒴 → ℝ} (hp : ∀ y ∈ 𝒴₀, p y ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue {C : Set 𝒴 | Disjoint 𝒴₀ C} p = sSup (p '' 𝒴₀) := by
  set M : ℝ := sSup (p '' 𝒴₀)
  have himg_ne : (p '' 𝒴₀).Nonempty := h𝒴₀.image p
  have himg_bdd : BddAbove (p '' 𝒴₀) := ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hp y hy).2⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨y₀, hy₀⟩ := h𝒴₀
    exact (hp y₀ hy₀).1.trans (le_csSup himg_bdd ⟨y₀, hy₀, rfl⟩)
  have hM1 : M ≤ 1 := csSup_le himg_ne (by rintro _ ⟨y, hy, rfl⟩; exact (hp y hy).2)
  refine adjustedPValue_eq_of_iff_Ioc hM0 hM1 fun α _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.disjoint_left, mem_conformalPredSet_iff, not_lt]
  exact ⟨fun h ↦ csSup_le himg_ne fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ h hy,
    fun hM y hy ↦ (le_csSup himg_bdd ⟨y, hy, rfl⟩).trans hM⟩

/-- Locally weighted regression nonconformity score `|y - μ x| / σ x`. -/
noncomputable def locallyWeightedScore {𝒳 : Type*} (μ σ : 𝒳 → ℝ) (y : ℝ) (x : 𝒳) : ℝ :=
  |y - μ x| / σ x

/-- Definitional equality for `locallyWeightedScore`. -/
theorem locallyWeightedScore_def {𝒳 : Type*} (μ σ : 𝒳 → ℝ) (y : ℝ) (x : 𝒳) :
    locallyWeightedScore μ σ y x = |y - μ x| / σ x := rfl

/-- Conformalized quantile regression (CQR) score `max (qlo x - y) (y - qhi x)`. -/
def cqrScore {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ) (y : ℝ) (x : 𝒳) : ℝ :=
  max (qlo x - y) (y - qhi x)

/-- Definitional equality for `cqrScore`. -/
theorem cqrScore_def {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ) (y : ℝ) (x : 𝒳) :
    cqrScore qlo qhi y x = max (qlo x - y) (y - qhi x) := rfl

private theorem p_locallyWeighted_antitone_right {κ 𝒳 : Type*} [Fintype κ] (S : ℝ → 𝒳 → ℝ)
    (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (hS : ∀ y x, S y x = locallyWeightedScore μ σ y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) :
    AntitoneOn (fun y ↦ fullCalibratedPValue S Xcal Ycal x y) (Set.Ici (μ x)) := by
  intro y₁ hy₁ y₂ hy₂ hle
  refine fullCalibratedPValue_anti_score S Xcal Ycal ?_
  rw [hS y₁ x, hS y₂ x, locallyWeightedScore_def, locallyWeightedScore_def]
  refine div_le_div_of_nonneg_right ?_ (hσ x).le
  rw [abs_of_nonneg (sub_nonneg.mpr hy₁), abs_of_nonneg (sub_nonneg.mpr hy₂)]
  linarith

private theorem p_locallyWeighted_monotone_left {κ 𝒳 : Type*} [Fintype κ] (S : ℝ → 𝒳 → ℝ)
    (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (hS : ∀ y x, S y x = locallyWeightedScore μ σ y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) :
    MonotoneOn (fun y ↦ fullCalibratedPValue S Xcal Ycal x y) (Set.Iic (μ x)) := by
  intro y₁ hy₁ y₂ hy₂ hle
  refine fullCalibratedPValue_anti_score S Xcal Ycal ?_
  rw [hS y₂ x, hS y₁ x, locallyWeightedScore_def, locallyWeightedScore_def]
  refine div_le_div_of_nonneg_right ?_ (hσ x).le
  rw [abs_of_nonpos (sub_nonpos.mpr hy₁), abs_of_nonpos (sub_nonpos.mpr hy₂)]
  linarith

private theorem p_cqr_antitone_right {κ 𝒳 : Type*} [Fintype κ] (S : ℝ → 𝒳 → ℝ)
    (qlo qhi : 𝒳 → ℝ) (hS : ∀ y x, S y x = cqrScore qlo qhi y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) :
    AntitoneOn (fun y ↦ fullCalibratedPValue S Xcal Ycal x y)
      (Set.Ici ((qlo x + qhi x) / 2)) := by
  intro y₁ hy₁ y₂ hy₂ hle
  refine fullCalibratedPValue_anti_score S Xcal Ycal ?_
  rw [hS y₁ x, hS y₂ x, cqrScore_def, cqrScore_def]
  have hy₁' : qlo x - y₁ ≤ y₁ - qhi x := by linarith [Set.mem_Ici.mp hy₁]
  have hy₂' : qlo x - y₂ ≤ y₂ - qhi x := by linarith [Set.mem_Ici.mp hy₂]
  rw [max_eq_right hy₁', max_eq_right hy₂']
  linarith

private theorem p_cqr_monotone_left {κ 𝒳 : Type*} [Fintype κ] (S : ℝ → 𝒳 → ℝ)
    (qlo qhi : 𝒳 → ℝ) (hS : ∀ y x, S y x = cqrScore qlo qhi y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) :
    MonotoneOn (fun y ↦ fullCalibratedPValue S Xcal Ycal x y)
      (Set.Iic ((qlo x + qhi x) / 2)) := by
  intro y₁ hy₁ y₂ hy₂ hle
  refine fullCalibratedPValue_anti_score S Xcal Ycal ?_
  rw [hS y₂ x, hS y₁ x, cqrScore_def, cqrScore_def]
  have hy₁' : y₁ - qhi x ≤ qlo x - y₁ := by linarith [Set.mem_Iic.mp hy₁]
  have hy₂' : y₂ - qhi x ≤ qlo x - y₂ := by linarith [Set.mem_Iic.mp hy₂]
  rw [max_eq_left hy₁', max_eq_left hy₂']
  linarith

/-- Explicit adjusted `p`-value for excluding `[a, b]` with the locally weighted score
`|y - μ x| / σ x`: `1` if `μ x ∈ [a, b]`, `p a` if `μ x < a`, and `p b` if `b < μ x`. -/
theorem adjustedPValue_excludeIcc_locallyWeighted {κ 𝒳 : Type*} [Fintype κ]
    (S : ℝ → 𝒳 → ℝ) (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (hS : ∀ y x, S y x = locallyWeightedScore μ σ y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) {a b : ℝ} (hab : a ≤ b) :
    let p := fullCalibratedPValue S Xcal Ycal x
    adjustedPValue {C : Set ℝ | Disjoint (Set.Icc a b) C} p =
      if μ x < a then p a else if b < μ x then p b else 1 := by
  intro p
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hp : ∀ y ∈ Set.Icc a b, p y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y
  rw [adjustedPValue_excludeSet hne hp]
  have himg_bdd : BddAbove (p '' Set.Icc a b) :=
    ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hp y hy).2⟩
  split_ifs with ha hb
  · refine le_antisymm (csSup_le (hne.image p) ?_)
        (le_csSup himg_bdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact p_locallyWeighted_antitone_right S μ σ hσ hS Xcal Ycal x
      ha.le (ha.le.trans hy.1) hy.1
  · refine le_antisymm (csSup_le (hne.image p) ?_)
        (le_csSup himg_bdd ⟨b, Set.right_mem_Icc.mpr hab, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact p_locallyWeighted_monotone_left S μ σ hσ hS Xcal Ycal x
      (hy.2.trans hb.le) hb.le hy.2
  · have hμ_mem : μ x ∈ Set.Icc a b := ⟨le_of_not_gt ha, le_of_not_gt hb⟩
    have hpμ1 : p (μ x) = 1 := by
      classical
      rw [show p (μ x) = fullCalibratedPValue S Xcal Ycal x (μ x) from rfl,
        fullCalibratedPValue_def]
      have hall : Finset.univ.filter (fun j : κ ↦ S (μ x) x ≤ S (Ycal j) (Xcal j)) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hS (μ x) x, hS (Ycal j) (Xcal j), locallyWeightedScore_def, locallyWeightedScore_def,
          sub_self, abs_zero, zero_div]
        exact div_nonneg (abs_nonneg _) (hσ (Xcal j)).le
      rw [hall, Finset.card_univ]
      have hne0 : ((Fintype.card κ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc ((1 + Fintype.card κ : ℕ) : ℝ) / ((Fintype.card κ + 1 : ℕ) : ℝ)
          = ((Fintype.card κ + 1 : ℕ) : ℝ) / ((Fintype.card κ + 1 : ℕ) : ℝ) := by
            congr 2; omega
        _ = 1 := div_self hne0
    refine le_antisymm (csSup_le (hne.image p) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ (hp y hy).2) ?_
    rw [← hpμ1]
    exact le_csSup himg_bdd ⟨μ x, hμ_mem, rfl⟩

/-- Explicit adjusted `p`-value for excluding `[a, b]` with the CQR score
`max (qlo x - y) (y - qhi x)` (center `mid := (qlo x + qhi x) / 2`):
`p a` if `mid < a`, `p b` if `b < mid`, and `p mid` if `mid ∈ [a, b]`. -/
theorem adjustedPValue_excludeIcc_cqr {κ 𝒳 : Type*} [Fintype κ]
    (S : ℝ → 𝒳 → ℝ) (qlo qhi : 𝒳 → ℝ)
    (hS : ∀ y x, S y x = cqrScore qlo qhi y x)
    (Xcal : κ → 𝒳) (Ycal : κ → ℝ) (x : 𝒳) {a b : ℝ} (hab : a ≤ b) :
    let p := fullCalibratedPValue S Xcal Ycal x
    let mid := (qlo x + qhi x) / 2
    adjustedPValue {C : Set ℝ | Disjoint (Set.Icc a b) C} p =
      if mid < a then p a else if b < mid then p b else p mid := by
  intro p mid
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hp : ∀ y ∈ Set.Icc a b, p y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y
  rw [adjustedPValue_excludeSet hne hp]
  have himg_bdd : BddAbove (p '' Set.Icc a b) :=
    ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hp y hy).2⟩
  split_ifs with ha hb
  · refine le_antisymm (csSup_le (hne.image p) ?_)
        (le_csSup himg_bdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact p_cqr_antitone_right S qlo qhi hS Xcal Ycal x
      ha.le (ha.le.trans hy.1) hy.1
  · refine le_antisymm (csSup_le (hne.image p) ?_)
        (le_csSup himg_bdd ⟨b, Set.right_mem_Icc.mpr hab, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact p_cqr_monotone_left S qlo qhi hS Xcal Ycal x
      (hy.2.trans hb.le) hb.le hy.2
  · have hmid_mem : mid ∈ Set.Icc a b := ⟨le_of_not_gt ha, le_of_not_gt hb⟩
    refine le_antisymm (csSup_le (hne.image p) ?_)
        (le_csSup himg_bdd ⟨mid, hmid_mem, rfl⟩)
    rintro _ ⟨y, _, rfl⟩
    rcases le_or_gt mid y with hmy | hym
    · exact p_cqr_antitone_right S qlo qhi hS Xcal Ycal x le_rfl hmy hmy
    · exact p_cqr_monotone_left S qlo qhi hS Xcal Ycal x hym.le le_rfl hym.le

/-- Shared helper for length-restricted regression intervals when the sublevel set
`{y | S y x ≤ sk}` has Lebesgue measure `≤ 2 * lam` iff `sk ≤ A`. -/
private theorem adjustedPValue_length_of_score_iff {n : ℕ} {𝒳 : Type*}
    (S : ℝ → 𝒳 → ℝ) (Xcal : Fin n → 𝒳) (Ycal : Fin n → ℝ) (x : 𝒳)
    {lam A : ℝ}
    (h_sublevel : ∀ sk : ℝ,
      volume {y : ℝ | (S y x : EReal) ≤ (sk : EReal)} ≤ ENNReal.ofReal (2 * lam) ↔ sk ≤ A) :
    let p := fullCalibratedPValue S Xcal Ycal x
    adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)} p =
      ((1 + #(Finset.univ.filter fun j : Fin n ↦ A < S (Ycal j) (Xcal j)) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
  classical
  intro p
  set s : Fin n → ℝ := fun j ↦ S (Ycal j) (Xcal j)
  set q₀ : ℝ := ((1 + #(Finset.univ.filter fun j : Fin n ↦ A < s j) : ℕ) : ℝ) /
    ((n + 1 : ℕ) : ℝ)
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₀_le1 : q₀ ≤ 1 := by
    rw [div_le_one (by positivity)]
    norm_cast
    have hle : #(Finset.univ.filter fun j : Fin n ↦ A < s j) ≤ n := by
      simpa using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ A < s j)
    omega
  have h_mem_iff : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      conformalPredSet p α ∈ {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)} ↔ q₀ ≤ α := by
    intro α hα
    rw [Set.mem_ofPred_eq, conformalPredSet_fullCalibratedPValue_eq_setOf_le S Xcal Ycal x
      hα.1.le hα.2]
    set k : ℕ := ⌈(1 - α) * ((n : ℝ) + 1)⌉₊
    by_cases hk0 : k = 0
    · have hset_empty : {y : ℝ | (S y x : EReal) ≤ calScoreOrderStat s k} = ∅ := by
        ext y
        simp [hk0]
      have hvol0 : volume {y : ℝ | (S y x : EReal) ≤ calScoreOrderStat s k} ≤
          ENNReal.ofReal (2 * lam) := by
        simp [hset_empty]
      have hα_eq1 : α = 1 := by
        have hle0 : (1 - α) * ((n : ℝ) + 1) ≤ 0 := by
          have := (Nat.ceil_le (a := (1 - α) * ((n : ℝ) + 1)) (n := 0)).mp (by omega)
          simpa using this
        have h1a : 1 - α ≤ 0 := nonpos_of_mul_nonpos_left hle0 (by positivity)
        linarith [hα.2]
      exact ⟨fun _ ↦ hα_eq1 ▸ hq₀_le1, fun _ ↦ hvol0⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hkn : k ≤ n
      · rw [calScoreOrderStat_eq_coe s hk1 hkn]
        set sk : ℝ := calScoreOrderStatReal s k
        rw [h_sublevel sk]
        have hk_le_iff : sk ≤ A ↔ #(Finset.univ.filter fun j : Fin n ↦ A < s j) ≤ n - k := by
          have hperm : #(Finset.univ.filter fun j : Fin n ↦ A < s j) =
              #(Finset.univ.filter fun j : Fin n ↦ A < (s ∘ Tuple.sort s) j) := by
            rw [Finset.card_filter, Finset.card_filter]
            exact (Equiv.sum_comp (Tuple.sort s) fun j ↦ if A < s j then (1 : ℕ) else 0).symm
          have hpart : #(Finset.univ.filter fun j : Fin n ↦ (s ∘ Tuple.sort s) j ≤ A) +
              #(Finset.univ.filter fun j : Fin n ↦ A < (s ∘ Tuple.sort s) j) = n := by
            have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ (s ∘ Tuple.sort s) j ≤ A)
                (Finset.univ.filter fun j : Fin n ↦ A < (s ∘ Tuple.sort s) j) := by
              rw [Finset.disjoint_filter]
              intro j _ h1 h2
              linarith
            have hunion : (Finset.univ.filter fun j : Fin n ↦ (s ∘ Tuple.sort s) j ≤ A) ∪
                (Finset.univ.filter fun j : Fin n ↦ A < (s ∘ Tuple.sort s) j) = Finset.univ := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact le_or_gt ((s ∘ Tuple.sort s) j) A
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
          let idx : Fin n := ⟨k - 1, by omega⟩
          have hlt_iff : k - 1 < #(Finset.univ.filter fun j : Fin n ↦ (s ∘ Tuple.sort s) j ≤ A) ↔
              (s ∘ Tuple.sort s) idx ≤ A :=
            Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort s) (j := idx) (a := A)
          have hsk_eq : sk = (s ∘ Tuple.sort s) idx := by
            rw [show sk = calScoreOrderStatReal s k from rfl, calScoreOrderStatReal_def]
            split_ifs with h
            · rfl
            · exact absurd ⟨hk1, hkn⟩ h
          rw [hsk_eq, ← hlt_iff, hperm]
          omega
        rw [hk_le_iff]
        set c : ℕ := #(Finset.univ.filter fun j : Fin n ↦ A < s j)
        have hc_le : c ≤ n := by
          simpa using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ A < s j)
        have hk_ceil : ∀ m : ℕ, k ≤ m ↔ (1 - α) * ((n : ℝ) + 1) ≤ m := fun m ↦ Nat.ceil_le
        have hc_iff : c ≤ n - k ↔ k ≤ n - c := by omega
        rw [hc_iff, hk_ceil]
        have hcast : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc_le
        rw [hcast, show q₀ = ((1 + c : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) from rfl,
          div_le_iff₀ (by positivity)]
        push_cast
        constructor <;> intro h <;> linarith
      · have hnk : n < k := lt_of_not_ge hkn
        rw [calScoreOrderStat_of_lt s hnk]
        have hset_univ : {y : ℝ | (S y x : EReal) ≤ ⊤} = Set.univ := by
          ext y
          simp
        rw [hset_univ, Real.volume_univ]
        have hnot_vol : ¬ (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (2 * lam) := by
          rw [top_le_iff]
          exact ENNReal.ofReal_ne_top
        have hlt_q0 : α < q₀ := by
          have hk_gt : (n : ℝ) < (1 - α) * ((n : ℝ) + 1) := by
            by_contra hle
            push Not at hle
            have : k ≤ n := Nat.ceil_le.mpr hle
            omega
          have hα_lt : α < 1 / ((n : ℝ) + 1) := by
            rw [lt_div_iff₀ (by positivity)]
            linarith
          have h1_le : 1 / ((n : ℝ) + 1) ≤ q₀ := by
            have hnum :
                (1 : ℝ) ≤ ((1 + #(Finset.univ.filter fun j : Fin n ↦ A < s j) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_add_right 1 (#(Finset.univ.filter fun j : Fin n ↦ A < s j))
            simpa [q₀] using
              div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))
          exact hα_lt.trans_le h1_le
        exact ⟨fun h ↦ absurd h hnot_vol, fun h ↦ absurd (hlt_q0.trans_le h) (lt_irrefl α)⟩
  exact adjustedPValue_eq_of_iff_Ioc hq₀_pos.le hq₀_le1 h_mem_iff

/-- Length-constrained adjusted `p`-value (`ℐ = {C | volume C ≤ 2 * λ₀}`) for the locally
weighted score `|y - μ x| / σ x` with `σ x > 0` and `λ₀ > 0`:
`(n + 1)⁻¹ * (1 + #{j | λ₀ / σ x < S (Ycal j) (Xcal j)})`. -/
theorem adjustedPValue_length_locallyWeighted {n : ℕ} {𝒳 : Type*}
    (S : ℝ → 𝒳 → ℝ) (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (hS : ∀ y x, S y x = locallyWeightedScore μ σ y x)
    (Xcal : Fin n → 𝒳) (Ycal : Fin n → ℝ) (x : 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    let p := fullCalibratedPValue S Xcal Ycal x
    adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)} p =
      ((1 + #(Finset.univ.filter fun j : Fin n ↦ lam / σ x < S (Ycal j) (Xcal j)) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
  refine adjustedPValue_length_of_score_iff S Xcal Ycal x fun sk ↦ ?_
  have hset_eq : {y : ℝ | (S y x : EReal) ≤ (sk : EReal)} =
      {y : ℝ | |y - μ x| ≤ sk * σ x} := by
    ext y
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, hS, locallyWeightedScore_def,
      div_le_iff₀ (hσ x)]
  rw [hset_eq]
  have hA_pos : 0 < lam / σ x := div_pos hlam (hσ x)
  by_cases hsk0 : sk < 0
  · have hem : {y : ℝ | |y - μ x| ≤ sk * σ x} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hneg : sk * σ x < 0 := mul_neg_of_neg_of_pos hsk0 (hσ x)
      linarith [abs_nonneg (y - μ x)]
    rw [hem, measure_empty]
    exact ⟨fun _ ↦ (hsk0.trans hA_pos).le, fun _ ↦ by simp⟩
  · have hsk_nn : 0 ≤ sk := le_of_not_gt hsk0
    have hIcc : {y : ℝ | |y - μ x| ≤ sk * σ x} =
        Set.Icc (μ x - sk * σ x) (μ x + sk * σ x) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hIcc, Real.volume_Icc]
    have hdiff : μ x + sk * σ x - (μ x - sk * σ x) = 2 * (sk * σ x) := by ring
    rw [hdiff, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (hσ x)]
    constructor <;> intro h <;> linarith

/-- Length-constrained adjusted `p`-value (`ℐ = {C | volume C ≤ 2 * λ₀}`) for the CQR score
`max (qlo x - y) (y - qhi x)`:
`(n + 1)⁻¹ * (1 + #{j | λ₀ - (qhi x - qlo x) / 2 < S (Ycal j) (Xcal j)})`. -/
theorem adjustedPValue_length_cqr {n : ℕ} {𝒳 : Type*}
    (S : ℝ → 𝒳 → ℝ) (qlo qhi : 𝒳 → ℝ)
    (hS : ∀ y x, S y x = cqrScore qlo qhi y x)
    (Xcal : Fin n → 𝒳) (Ycal : Fin n → ℝ) (x : 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    let p := fullCalibratedPValue S Xcal Ycal x
    let A := lam - (qhi x - qlo x) / 2
    adjustedPValue {C : Set ℝ | volume C ≤ ENNReal.ofReal (2 * lam)} p =
      ((1 + #(Finset.univ.filter fun j : Fin n ↦ A < S (Ycal j) (Xcal j)) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
  refine adjustedPValue_length_of_score_iff S Xcal Ycal x fun sk ↦ ?_
  have hset_eq : {y : ℝ | (S y x : EReal) ≤ (sk : EReal)} =
      Set.Icc (qlo x - sk) (qhi x + sk) := by
    ext y
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, hS, cqrScore_def, max_le_iff,
      Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hset_eq, Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hdiff : qhi x + sk - (qlo x - sk) = (qhi x - qlo x) + 2 * sk := by ring
  rw [hdiff]
  constructor <;> intro h <;> linarith

/-- Signal-localization adjusted `p`-value for `ℐ = {C | ∃ ℓ, C ⊆ 𝒞 ℓ}`: when every `𝒞 ℓ` has
nonempty complement and `p y ∈ [0, 1]`,
`adjustedPValue ℐ p = Finset.univ.inf' Finset.univ_nonempty (fun ℓ ↦ sSup (p '' (𝒞 ℓ)ᶜ))`. -/
theorem adjustedPValue_localizing {L : ℕ} (hL : 0 < L) {𝒴 : Type*} (𝒞 : Fin L → Set 𝒴)
    (hcompl : ∀ ℓ : Fin L, (𝒞 ℓ)ᶜ.Nonempty) {p : 𝒴 → ℝ} (hp : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue {C : Set 𝒴 | ∃ ℓ : Fin L, C ⊆ 𝒞 ℓ} p =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun ℓ : Fin L ↦ sSup (p '' (𝒞 ℓ)ᶜ) := by
  classical
  have hne_fin : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let q_ℓ : Fin L → ℝ := fun ℓ ↦ sSup (p '' (𝒞 ℓ)ᶜ)
  have hq_mem : ∀ ℓ, q_ℓ ℓ ∈ Set.Icc (0 : ℝ) 1 := by
    intro ℓ
    have hne : (p '' (𝒞 ℓ)ᶜ).Nonempty := (hcompl ℓ).image p
    have hbdd : BddAbove (p '' (𝒞 ℓ)ᶜ) := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (hp y).2⟩
    obtain ⟨y₀, hy₀⟩ := hcompl ℓ
    exact ⟨(hp y₀).1.trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩),
      csSup_le hne fun _ ⟨y, _, hy_eq⟩ ↦ hy_eq ▸ (hp y).2⟩
  set M : ℝ := Finset.univ.inf' hne_fin q_ℓ
  obtain ⟨ℓ₀, _, hℓ₀_eq⟩ := Finset.exists_mem_eq_inf' hne_fin q_ℓ
  have hM0 : 0 ≤ M := by
    rw [show M = Finset.univ.inf' hne_fin q_ℓ from rfl, hℓ₀_eq]
    exact (hq_mem ℓ₀).1
  have hM1 : M ≤ 1 := by
    rw [show M = Finset.univ.inf' hne_fin q_ℓ from rfl, hℓ₀_eq]
    exact (hq_mem ℓ₀).2
  exact adjustedPValue_eq_of_iff_Ioc hM0 hM1 fun α _ ↦ by
    rw [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ℓ, hsub⟩
      have hqℓ_le : q_ℓ ℓ ≤ α := by
        refine csSup_le ((hcompl ℓ).image p) ?_
        rintro _ ⟨y, hy, rfl⟩
        by_contra hlt
        exact hy (hsub (lt_of_not_ge hlt))
      exact (Finset.inf'_le q_ℓ (Finset.mem_univ ℓ)).trans hqℓ_le
    · intro hM
      refine ⟨ℓ₀, fun y hy ↦ ?_⟩
      by_contra hyc
      have hbdd : BddAbove (p '' (𝒞 ℓ₀)ᶜ) := ⟨1, by rintro _ ⟨z, _, rfl⟩; exact (hp z).2⟩
      have hle : p y ≤ q_ℓ ℓ₀ := le_csSup hbdd ⟨y, hyc, rfl⟩
      have hlt : α < q_ℓ ℓ₀ := lt_of_lt_of_le hy hle
      have hM_lt : M < q_ℓ ℓ₀ := hM.trans_lt hlt
      exact absurd hℓ₀_eq hM_lt.ne

end Papers.arxiv_2403_12295
