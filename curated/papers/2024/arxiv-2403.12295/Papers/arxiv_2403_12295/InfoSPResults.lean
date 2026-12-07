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

public import Papers.arxiv_2403_12295.ConformalDependence

import Papers.arxiv_2403_12295.GeneralFCR

/-!
# `InfoSP` FCR and Informative FDR Control (Theorem `thm-gen-basic` and Corollary)

Formalizes Section 3.1 (`\label{sec:Ralphagen}`), Theorem `\label{thm-gen-basic}`, the
unnumbered informative FDR corollary (lines 638--640), and Section F.1 (`\label{sec:thm-gen-basic}`)
of Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`):

1. **Full-calibrated / exchangeable (and i.i.d.) `InfoSP` FCR control**:
   `infoSP_fullCalib_fcr_le`, `infoSP_fullCalib_fcr_le_of_finite`,
   `infoSP_fullCalib_fcr_le_of_intervalDownward`,
   `infoSP_fullCalib_iid_fcr_le`, `infoSP_fullCalib_iid_fcr_le_of_finite`,
   and classification post-processing `infoSP_postProcessClassif_fullCalib_fcr_le`.
2. **Class-calibrated / class-conditional `InfoSP` FCR control**:
   `infoSP_classCalib_fcr_le`, `infoSP_classCalib_fcr_le_of_finite`, and
   `infoSP_postProcessClassif_classCalib_fcr_le`.
3. **`InfoSP` informative FDR control**:
   `infoSP_fullCalib_fdr_le`, `infoSP_fullCalib_fdr_le_of_finite`,
   `infoSP_classCalib_fdr_le`, and `infoSP_classCalib_fdr_le_of_finite`.
4. **Reusable measurability/integrability helpers** for selective FCP, informative FDP, and
   classification post-processing of `InfoSP` procedures.

## Main declarations

- `integrable_selectiveFCP_infoSPProc`,
  `integrable_informativeFDP_infoSPSelection`,
  `measurable_selectiveFCP_postProcess_infoSPProc`,
  `infoSP_postProcess_le_raw`.
- `infoSP_fullCalib_fcr_le`, `infoSP_fullCalib_fcr_le_of_finite`,
  `infoSP_fullCalib_fcr_le_of_intervalDownward`,
  `infoSP_fullCalib_iid_fcr_le`, `infoSP_fullCalib_iid_fcr_le_of_finite`,
  `infoSP_postProcessClassif_fullCalib_fcr_le`.
- `infoSP_classCalib_fcr_le`, `infoSP_classCalib_fcr_le_of_finite`,
  `infoSP_postProcessClassif_classCalib_fcr_le`.
- `infoSP_fullCalib_fdr_le`, `infoSP_fullCalib_fdr_le_of_finite`,
  `infoSP_classCalib_fdr_le`, `infoSP_classCalib_fdr_le_of_finite`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{sec:BasicMethod}`, `\label{sec:Ralphagen}`, `\label{thm-gen-basic}`,
  `\label{sec:thm-gen-basic}`: `infoSP_fullCalib_fcr_le`, `infoSP_fullCalib_fcr_le_of_finite`,
  `infoSP_fullCalib_fcr_le_of_intervalDownward`, `infoSP_fullCalib_iid_fcr_le`,
  `infoSP_fullCalib_iid_fcr_le_of_finite`, `infoSP_postProcessClassif_fullCalib_fcr_le`,
  `infoSP_classCalib_fcr_le`, `infoSP_classCalib_fcr_le_of_finite`,
  `infoSP_postProcessClassif_classCalib_fcr_le`.
- Unnumbered corollary (lines 638--640): `infoSP_fullCalib_fdr_le`,
  `infoSP_fullCalib_fdr_le_of_finite`, `infoSP_classCalib_fdr_le`,
  `infoSP_classCalib_fdr_le_of_finite`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Shared measurability, empty-collection, and post-processing helpers -/

section Helpers

private theorem measurable_of_finset_dom {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private theorem measurable_sigma {α γ : Type*} {β : α → Type*}
    [∀ a, MeasurableSpace (β a)] [MeasurableSpace γ]
    {g : Sigma β → γ} (hg : ∀ a, Measurable fun b ↦ g ⟨a, b⟩) : Measurable g :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun a ↦ hg a hs

private theorem measurable_sigmaMk {α : Type*} {β : α → Type*}
    [∀ a, MeasurableSpace (β a)] (a : α) : Measurable (Sigma.mk a : β a → Sigma β) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs a

private theorem indepFun_sigma_subtype {Ω 𝒲₀ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒲₀] [∀ a, MeasurableSpace (β a)]
    {μ : Measure Ω} {U : Ω → ℝ} {W₀ : Ω → 𝒲₀}
    (hind : IndepFun U W₀ μ) (i : ι) (P : 𝒲₀ → Prop) (hW_range : ∀ ω, P (W₀ ω))
    (f : {w : 𝒲₀ // P w} → β i) (hf : Measurable f) :
    IndepFun U (fun ω ↦ (⟨i, f ⟨W₀ ω, hW_range ω⟩⟩ : Sigma β)) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hC : MeasurableSet (f ⁻¹' (Sigma.mk i ⁻¹' B)) := hf (measurable_sigmaMk i hB)
  rw [MeasurableSpace.measurableSet_comap] at hC
  obtain ⟨B', hB', hB'_eq⟩ := hC
  have hpre : (fun ω ↦ (⟨i, f ⟨W₀ ω, hW_range ω⟩⟩ : Sigma β)) ⁻¹' B = W₀ ⁻¹' B' := by
    ext ω
    simp only [Set.mem_preimage]
    have hmem : (⟨W₀ ω, hW_range ω⟩ : {w : 𝒲₀ // P w}) ∈ Subtype.val ⁻¹' B' ↔ W₀ ω ∈ B' := Iff.rfl
    rw [← hmem, hB'_eq]
    rfl
  rw [hpre]
  exact hind.measure_inter_preimage_eq_mul A B' hA hB'

private theorem bhThreshold_lt_one {ι : Type*} [Fintype ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card ι) :
    bhThreshold ι α k < 1 := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos hk_le)
  rw [bhThreshold_def, div_lt_one hcard_pos]
  calc α * (k : ℝ) ≤ α * (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le) hα0
    _ < 1 * (Fintype.card ι : ℝ) := mul_lt_mul_of_pos_right hα1 hcard_pos
    _ = Fintype.card ι := one_mul _

private theorem adjustedPValue_empty {𝒴 : Type*} (p : 𝒴 → ℝ) :
    adjustedPValue (∅ : Set (Set 𝒴)) p = 1 := by
  classical
  rw [adjustedPValue_def]
  simp

private theorem infoSPSelection_empty_eq_empty {ι 𝒴 : Type*} [Fintype ι]
    (p : ι → 𝒴 → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    infoSPSelection (∅ : Set (Set 𝒴)) p α = ∅ := by
  classical
  ext i
  simp only [infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff, adjustedPValue_empty,
    Finset.notMem_empty, iff_false, not_and, not_le]
  intro hpos
  exact bhThreshold_lt_one hα0 hα1 hpos (stepUpCount_le_card _ _)

private theorem empty_mem_of_nonempty_downward {𝒴 : Type*} {ℐ : Set (Set 𝒴)}
    (hdown : IsDownwardClosed ℐ) (hne : ℐ.Nonempty) : ∅ ∈ ℐ := by
  obtain ⟨C, hC⟩ := hne
  exact hdown (Set.empty_subset C) hC

private theorem conformalRankTerm_eq_grid_local {N : ℕ} (v : Fin (N + 1) → ℝ) (u s : ℝ) :
    conformalRankTerm v u s =
      conformalRankTerm v ((((descRankIdx N u).1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) s := by
  have hgrid : descRankIdx N ((((descRankIdx N u).1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) =
      descRankIdx N u := by
    have h := descRankIdx_div N (k := (descRankIdx N u).1 + 1) (by omega)
      (by have := (descRankIdx N u).2; omega)
    ext
    simpa using congrArg Fin.val h
  change (((if sortedDesc v (descRankIdx N u) < s then 1 else 0) +
      #(@Finset.filter (Fin (N + 1)) (fun k ↦ s ≤ v k) (Classical.decPred _) Finset.univ) : ℕ) :
      ℝ) / ((N + 1 : ℕ) : ℝ) =
    (((if sortedDesc v (descRankIdx N ((((descRankIdx N u).1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) <
        s then 1 else 0) +
      #(@Finset.filter (Fin (N + 1)) (fun k ↦ s ≤ v k) (Classical.decPred _) Finset.univ) : ℕ) :
      ℝ) / ((N + 1 : ℕ) : ℝ)
  rw [hgrid]

private theorem conformalRankTerm_anti_score {N : ℕ} (v : Fin (N + 1) → ℝ) (u : ℝ)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    conformalRankTerm v u s₂ ≤ conformalRankTerm v u s₁ := by
  classical
  change (((if sortedDesc v (descRankIdx N u) < s₂ then 1 else 0) +
      #(Finset.univ.filter fun k : Fin (N + 1) ↦ s₂ ≤ v k) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
    (((if sortedDesc v (descRankIdx N u) < s₁ then 1 else 0) +
      #(Finset.univ.filter fun k : Fin (N + 1) ↦ s₁ ≤ v k) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  set k₀ := descRankIdx N u
  have hsub : (Finset.univ.filter fun k : Fin (N + 1) ↦ s₂ ≤ v k) ⊆
      Finset.univ.filter fun k : Fin (N + 1) ↦ s₁ ≤ v k := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hs.trans hk
  by_cases h₂ : sortedDesc v k₀ < s₂
  · by_cases h₁ : sortedDesc v k₀ < s₁
    · simp only [h₁, h₂, ↓reduceIte]
      exact Nat.add_le_add_left (Finset.card_le_card hsub) 1
    · simp only [h₁, h₂, ↓reduceIte, zero_add]
      have hle_k₀ : s₁ ≤ sortedDesc v k₀ := not_lt.mp h₁
      have hc₁ : #(Finset.univ.filter fun k : Fin (N + 1) ↦ s₁ ≤ v k) =
          #(Finset.univ.filter fun k : Fin (N + 1) ↦ s₁ ≤ sortedDesc v k) := by
        simpa using (card_filter_le_sortedDesc v s₁).symm
      have hc₂ : #(Finset.univ.filter fun k : Fin (N + 1) ↦ s₂ ≤ v k) =
          #(Finset.univ.filter fun k : Fin (N + 1) ↦ s₂ ≤ sortedDesc v k) := by
        simpa using (card_filter_le_sortedDesc v s₂).symm
      rw [hc₁, hc₂]
      have hssub : (Finset.univ.filter fun k : Fin (N + 1) ↦ s₂ ≤ sortedDesc v k) ⊂
          Finset.univ.filter fun k : Fin (N + 1) ↦ s₁ ≤ sortedDesc v k := by
        rw [Finset.ssubset_iff_of_subset fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hs.trans hk]
        refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_k₀⟩, fun hmem ↦ ?_⟩
        exact absurd (Finset.mem_filter.mp hmem).2 (not_le.mpr h₂)
      have hlt := Finset.card_lt_card hssub
      omega
  · have h₁ : ¬ sortedDesc v k₀ < s₁ := fun h ↦ h₂ (lt_of_lt_of_le h hs)
    simp only [h₁, h₂, ↓reduceIte, zero_add]
    exact Finset.card_le_card hsub

private theorem ordConnected_preimage_anti_of_score {f p : ℝ → ℝ}
    (hord : ∀ s : ℝ, {y : ℝ | f y ≤ s}.OrdConnected)
    (hp : ∀ y₁ y₂, f y₁ ≤ f y₂ → p y₂ ≤ p y₁) (t : ℝ) :
    {y : ℝ | t < p y}.OrdConnected := by
  refine ⟨fun y₁ hy₁ y₃ hy₃ y₂ hy₂ ↦ ?_⟩
  let s : ℝ := max (f y₁) (f y₃)
  have hy_mem : y₂ ∈ {y : ℝ | f y ≤ s} := (hord s).out
    (Set.mem_ofPred_eq.mpr (le_max_left _ _))
    (Set.mem_ofPred_eq.mpr (le_max_right _ _)) hy₂
  rcases le_total (f y₁) (f y₃) with h13 | h31
  · exact lt_of_lt_of_le hy₃ (hp y₂ y₃ ((Set.mem_ofPred_eq.mp hy_mem).trans (max_eq_right h13).le))
  · exact lt_of_lt_of_le hy₁ (hp y₂ y₁ ((Set.mem_ofPred_eq.mp hy_mem).trans (max_eq_left h31).le))

private theorem measurable_adjustedPValue_fullCalibPsi_of_finite {n m : ℕ} {𝒴 : Type*}
    [Finite 𝒴] (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {i j : Fin m} (hj : j ≠ i) (u : ℝ)
    {P : FullCalibCondSpace n 𝒴 i → Prop} :
    Measurable fun w : {w : FullCalibCondSpace n 𝒴 i // P w} ↦
      adjustedPValue ℐ (fullCalibPsi n i u w.1 j) := by
  have hmeas : Measurable fun w : FullCalibCondSpace n 𝒴 i ↦
      adjustedPValue ℐ (fullCalibPsi n i u w j) := by
    refine measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ ?_
    have h_eq : (fun w : FullCalibCondSpace n 𝒴 i ↦ fullCalibPsi n i u w j y) =
        fun w ↦ conformalRankTerm w.1 u (w.2 ⟨j, hj⟩ y) := by
      funext w
      change (if h : j = i then u else conformalRankTerm w.1 u (w.2 ⟨j, h⟩ y)) = _
      simp [hj]
    rw [h_eq]
    have hs : Measurable fun w : FullCalibCondSpace n 𝒴 i ↦ w.2 ⟨j, hj⟩ y :=
      (measurable_pi_apply y).comp
        ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)
    exact measurable_conformalRankTerm measurable_fst hs u
  exact hmeas.comp measurable_subtype_coe

private theorem measurable_adjustedPValue_classCalibPsi_of_finite {n m : ℕ} {𝒴 : Type*}
    [Finite 𝒴] (Y : Fin (n + m) → 𝒴) (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {i j : Fin m} (hj : j ≠ i) (u : ℝ)
    {P : ClassCalibCondSpace Y i → Prop} :
    Measurable fun w : {w : ClassCalibCondSpace Y i // P w} ↦
      adjustedPValue ℐ (classCalibPsi Y i u w.1 j) := by
  classical
  have hmeas : Measurable fun w : ClassCalibCondSpace Y i ↦
      adjustedPValue ℐ (classCalibPsi Y i u w j) := by
    refine measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ ?_
    by_cases hy : y = Y (Fin.natAdd n i)
    · have h_eq : (fun w : ClassCalibCondSpace Y i ↦ classCalibPsi Y i u w j y) =
          fun w ↦ conformalRankTerm w.1 u (w.2.1 ⟨j, hj⟩) := by
        funext w
        change (if h1 : j = i then u
          else if h2 : y = Y (Fin.natAdd n i) then conformalRankTerm w.1 u (w.2.1 ⟨j, h1⟩)
          else w.2.2 ⟨j, h1⟩ ⟨y, h2⟩) = _
        simp [hj, hy]
      rw [h_eq]
      have hs : Measurable fun w : ClassCalibCondSpace Y i ↦ w.2.1 ⟨j, hj⟩ :=
        (measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp
          (measurable_fst.comp measurable_snd)
      exact measurable_conformalRankTerm measurable_fst hs u
    · have h_eq : (fun w : ClassCalibCondSpace Y i ↦ classCalibPsi Y i u w j y) =
          fun w ↦ w.2.2 ⟨j, hj⟩ ⟨y, hy⟩ := by
        funext w
        change (if h1 : j = i then u
          else if h2 : y = Y (Fin.natAdd n i) then conformalRankTerm w.1 u (w.2.1 ⟨j, h1⟩)
          else w.2.2 ⟨j, h1⟩ ⟨y, h2⟩) = _
        simp [hj, hy]
      rw [h_eq]
      exact (measurable_pi_apply (⟨y, hy⟩ : {y' : 𝒴 // y' ≠ Y (Fin.natAdd n i)})).comp
        ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp
          (measurable_snd.comp measurable_snd))
  exact hmeas.comp measurable_subtype_coe

private theorem measurable_selectiveFCP_infoSPProc {ι 𝒴 Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (ℐ : Set (Set 𝒴)) {p : Ω → ι → 𝒴 → ℝ} {Y : Ω → ι → 𝒴} (α : ℝ)
    (hq_meas : ∀ i : ι, Measurable fun ω ↦ adjustedPValue ℐ (p ω i))
    (hp_true_meas : ∀ i : ι, Measurable fun ω ↦ p ω i (Y ω i)) :
    Measurable fun ω ↦ selectiveFCP (infoSPProc ℐ (p ω) α) (Y ω) := by
  classical
  let sel : Ω → Finset ι := fun ω ↦ infoSPSelection ℐ (p ω) α
  let thr : Ω → ℝ := fun ω ↦ infoSPThreshold ℐ (p ω) α
  have hsel_meas : Measurable sel := measurable_bhRejectionSet α hq_meas
  have hthr_meas : Measurable thr := by
    have hcard : Measurable fun ω ↦ (#(sel ω) : ℝ) :=
      (Measurable.of_discrete (f := fun T : Finset ι ↦ (#T : ℝ))).comp hsel_meas
    exact (measurable_const.mul hcard).div_const _
  have h_eq : (fun ω ↦ selectiveFCP (infoSPProc ℐ (p ω) α) (Y ω)) =
      fun ω ↦
        (∑ i : ι, if i ∈ sel ω ∧ p ω i (Y ω i) ≤ thr ω then (1 : ℝ) else 0) /
          ((max 1 #(sel ω) : ℕ) : ℝ) := by
    ext ω
    rw [selectiveFCP_def, infoSPProc_sel]
    congr 1
    have hcard :
        #(@Finset.filter ι (fun i ↦ Y ω i ∉ (infoSPProc ℐ (p ω) α).pred i)
          (Classical.decPred _) (sel ω)) =
        ∑ i : ι, if i ∈ sel ω ∧ p ω i (Y ω i) ≤ thr ω then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (sel ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [infoSPProc_pred, mem_conformalPredSet_iff, not_lt, hi, thr]
      · intro i _ hi
        simp [hi]
    rw [hcard]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [h_eq]
  have hnum : Measurable fun ω ↦
      ∑ i : ι, if i ∈ sel ω ∧ p ω i (Y ω i) ≤ thr ω then (1 : ℝ) else 0 := by
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet {ω | i ∈ sel ω} :=
      (Set.toFinite {T : Finset ι | i ∈ T}).measurableSet.preimage hsel_meas
    have hle : MeasurableSet {ω | p ω i (Y ω i) ≤ thr ω} :=
      measurableSet_le (hp_true_meas i) hthr_meas
    exact Measurable.ite (hmem.inter hle) measurable_const measurable_const
  exact hnum.div ((measurable_of_finset_dom (fun T : Finset ι ↦
    ((max 1 #T : ℕ) : ℝ))).comp hsel_meas)

/-- Integrability of `ω ↦ selectiveFCP (infoSPProc ℐ (p ω) α) (Y ω)` under any finite measure
when the adjusted `p`-values and true-label `p`-values are measurable. -/
theorem integrable_selectiveFCP_infoSPProc {ι 𝒴 Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℐ : Set (Set 𝒴)) {p : Ω → ι → 𝒴 → ℝ} {Y : Ω → ι → 𝒴} (α : ℝ)
    (hq_meas : ∀ i : ι, Measurable fun ω ↦ adjustedPValue ℐ (p ω i))
    (hp_true_meas : ∀ i : ι, Measurable fun ω ↦ p ω i (Y ω i)) :
    Integrable (fun ω ↦ selectiveFCP (infoSPProc ℐ (p ω) α) (Y ω)) μ := by
  refine Integrable.of_bound
    (measurable_selectiveFCP_infoSPProc ℐ α hq_meas hp_true_meas).aestronglyMeasurable
    1 (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]
  exact selectiveFCP_le_one _ _

/-- Integrability of `ω ↦ informativeFDP ℐ (infoSPSelection ℐ (p ω) α) (Y ω)` under any finite
measure when the adjusted `p`-values and non-informative membership events are measurable. -/
theorem integrable_informativeFDP_infoSPSelection {ι 𝒴 Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℐ : Set (Set 𝒴)) {p : Ω → ι → 𝒴 → ℝ} {Y : Ω → ι → 𝒴} (α : ℝ)
    (hq_meas : ∀ i : ι, Measurable fun ω ↦ adjustedPValue ℐ (p ω i))
    (hnull_meas : ∀ i : ι, MeasurableSet {ω | Y ω i ∉ ⋃₀ ℐ}) :
    Integrable (fun ω ↦ informativeFDP ℐ (infoSPSelection ℐ (p ω) α) (Y ω)) μ := by
  classical
  let sel : Ω → Finset ι := fun ω ↦ infoSPSelection ℐ (p ω) α
  have hsel_meas : Measurable sel := measurable_bhRejectionSet α hq_meas
  have h_eq : (fun ω ↦ informativeFDP ℐ (sel ω) (Y ω)) =
      fun ω ↦ (∑ i : ι, if i ∈ sel ω ∧ Y ω i ∉ ⋃₀ ℐ then (1 : ℝ) else 0) /
        ((max 1 #(sel ω) : ℕ) : ℝ) := by
    ext ω
    rw [informativeFDP_def]
    congr 1
    have hcard :
        #(@Finset.filter ι (fun i ↦ Y ω i ∉ ⋃₀ ℐ) (Classical.decPred _) (sel ω)) =
        ∑ i : ι, if i ∈ sel ω ∧ Y ω i ∉ ⋃₀ ℐ then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (sel ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hi; simp [hi]
    rw [hcard]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hmeas : Measurable fun ω ↦ informativeFDP ℐ (sel ω) (Y ω) := by
    rw [h_eq]
    have hnum : Measurable fun ω ↦
        ∑ i : ι, if i ∈ sel ω ∧ Y ω i ∉ ⋃₀ ℐ then (1 : ℝ) else 0 :=
      Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Measurable.ite (((Set.toFinite {T : Finset ι | i ∈ T}).measurableSet.preimage
          hsel_meas).inter (hnull_meas i)) measurable_const measurable_const
    exact hnum.div ((measurable_of_finset_dom (fun T : Finset ι ↦
      ((max 1 #T : ℕ) : ℝ))).comp hsel_meas)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
  have hnn : 0 ≤ informativeFDP ℐ (sel ω) (Y ω) := by
    rw [informativeFDP_def]; positivity
  have hle1 : informativeFDP ℐ (sel ω) (Y ω) ≤ 1 := by
    rw [informativeFDP_def, div_le_one (by positivity)]
    norm_cast
    exact (@Finset.card_filter_le ι (sel ω) (fun i ↦ Y ω i ∉ ⋃₀ ℐ) (Classical.decPred _)).trans
      (le_max_right 1 #(sel ω))
  rw [Real.norm_of_nonneg hnn]
  exact hle1

/-- Measurability of the selective FCP of `postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)` on
a finite discrete label space `𝒴`. -/
theorem measurable_selectiveFCP_postProcess_infoSPProc {ι 𝒴 Ω : Type*} [Fintype ι]
    [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {p : Ω → ι → 𝒴 → ℝ} (hp_meas : ∀ i y, Measurable fun ω ↦ p ω i y)
    {Y : Ω → ι → 𝒴} (hY_meas : ∀ i, Measurable fun ω ↦ Y ω i)
    (α : ℝ) (y₀ : Ω → ι → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    Measurable fun ω ↦ selectiveFCP (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)) (Y ω) := by
  classical
  let sel : Ω → Finset ι := fun ω ↦ infoSPSelection ℐ (p ω) α
  let thr : Ω → ℝ := fun ω ↦ infoSPThreshold ℐ (p ω) α
  have hq_meas : ∀ i : ι, Measurable fun ω ↦ adjustedPValue ℐ (p ω i) := fun i ↦
    measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ hp_meas i y
  have hsel_meas : Measurable sel := measurable_bhRejectionSet α hq_meas
  have hthr_meas : Measurable thr :=
    (measurable_const.mul ((measurable_of_finset_dom (fun T : Finset ι ↦ (#T : ℝ))).comp
      hsel_meas)).div_const _
  let bad : ι → Ω → Prop := fun i ω ↦
    i ∈ sel ω ∧ ((∀ y : 𝒴, p ω i y ≤ thr ω) ∧ Y ω i ≠ y₀ ω i ∨
      (∃ y : 𝒴, thr ω < p ω i y) ∧ p ω i (Y ω i) ≤ thr ω)
  have h_eq : (fun ω ↦ selectiveFCP (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)) (Y ω)) =
      fun ω ↦ (∑ i : ι, if bad i ω then (1 : ℝ) else 0) / ((max 1 #(sel ω) : ℕ) : ℝ) := by
    ext ω
    rw [selectiveFCP_def]
    congr 1
    have hcard : #(@Finset.filter ι
        (fun i ↦ Y ω i ∉ (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)).pred i)
        (Classical.decPred _) (sel ω)) = ∑ i : ι, if bad i ω then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (sel ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpred : (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)).pred i =
            @ite (Set 𝒴) (conformalPredSet (p ω i) (thr ω) = ∅) (Classical.propDecidable _)
              {y₀ ω i} (conformalPredSet (p ω i) (thr ω)) := rfl
        have hem_iff : conformalPredSet (p ω i) (thr ω) = ∅ ↔ ∀ y : 𝒴, p ω i y ≤ thr ω := by
          simp only [Set.eq_empty_iff_forall_notMem, mem_conformalPredSet_iff, not_lt]
        have hiff : bad i ω ↔
            Y ω i ∉ (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)).pred i := by
          rw [hpred]
          by_cases hem : conformalPredSet (p ω i) (thr ω) = ∅
          · have hall := hem_iff.mp hem
            have hnotex : ¬ ∃ y : 𝒴, thr ω < p ω i y := fun ⟨y, hy⟩ ↦ (not_lt.mpr (hall y)) hy
            simp [bad, hi, hem, hall, hnotex]
          · have hex : ∃ y : 𝒴, thr ω < p ω i y := by
              rw [hem_iff] at hem; push Not at hem; exact hem
            have hnotall : ¬ ∀ y : 𝒴, p ω i y ≤ thr ω := fun h ↦ hem (hem_iff.mpr h)
            simp [bad, hi, hem, hex, hnotall, mem_conformalPredSet_iff, not_lt]
        by_cases h1 : bad i ω
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
      · intro i _ hi; simp [bad, hi]
    change ((#(@Finset.filter ι (fun i ↦ Y ω i ∉
        (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)).pred i)
        (Classical.decPred _) (sel ω)) : ℕ) : ℝ) = _
    rw [hcard]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [h_eq]
  have hp_true_meas : ∀ i : ι, Measurable fun ω ↦ p ω i (Y ω i) := fun i ↦ by
    cases nonempty_fintype 𝒴
    have hsum : (fun ω ↦ p ω i (Y ω i)) =
        fun ω ↦ ∑ y : 𝒴, if Y ω i = y then p ω i y else 0 := by
      ext ω
      rw [Finset.sum_eq_single (Y ω i)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    exact Finset.measurable_fun_sum Finset.univ fun y _ ↦
      Measurable.ite (measurableSet_eq_fun (hY_meas i) measurable_const)
        (hp_meas i y) measurable_const
  have hnum : Measurable fun ω ↦ ∑ i : ι, if bad i ω then (1 : ℝ) else 0 := by
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet {ω | i ∈ sel ω} :=
      (Set.toFinite {T : Finset ι | i ∈ T}).measurableSet.preimage hsel_meas
    have hall : MeasurableSet {ω | ∀ y : 𝒴, p ω i y ≤ thr ω} := by
      rw [show {ω | ∀ y : 𝒴, p ω i y ≤ thr ω} = ⋂ y : 𝒴, {ω | p ω i y ≤ thr ω} by ext ω; simp]
      exact MeasurableSet.iInter fun y ↦ measurableSet_le (hp_meas i y) hthr_meas
    have hne : MeasurableSet {ω | Y ω i ≠ y₀ ω i} :=
      (measurableSet_eq_fun (hY_meas i) (hy₀_meas i)).compl
    have hex : MeasurableSet {ω | ∃ y : 𝒴, thr ω < p ω i y} := by
      rw [show {ω | ∃ y : 𝒴, thr ω < p ω i y} = ⋃ y : 𝒴, {ω | thr ω < p ω i y} by ext ω; simp]
      exact MeasurableSet.iUnion fun y ↦ measurableSet_lt hthr_meas (hp_meas i y)
    have hle : MeasurableSet {ω | p ω i (Y ω i) ≤ thr ω} :=
      measurableSet_le (hp_true_meas i) hthr_meas
    exact Measurable.ite (hmem.inter ((hall.inter hne).union (hex.inter hle)))
      measurable_const measurable_const
  exact hnum.div ((measurable_of_finset_dom (fun T : Finset ι ↦ ((max 1 #T : ℕ) : ℝ))).comp
    hsel_meas)

/-- Monotonicity of FCR under classification post-processing `postProcessClassif` on a finite
label space `𝒴`. -/
theorem infoSP_postProcess_le_raw {ι 𝒴 Ω : Type*} [Fintype ι] [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {p : Ω → ι → 𝒴 → ℝ} (hp_meas : ∀ i y, Measurable fun ω ↦ p ω i y)
    {Y : Ω → ι → 𝒴} (hY_meas : ∀ i, Measurable fun ω ↦ Y ω i)
    (α : ℝ) (y₀ : Ω → ι → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    selectiveFCR μ (fun ω ↦ postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)) Y ≤
      selectiveFCR μ (fun ω ↦ infoSPProc ℐ (p ω) α) Y := by
  classical
  have hq_meas : ∀ i : ι, Measurable fun ω ↦ adjustedPValue ℐ (p ω i) := fun i ↦
    measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ hp_meas i y
  have hp_true_meas : ∀ i : ι, Measurable fun ω ↦ p ω i (Y ω i) := fun i ↦ by
    cases nonempty_fintype 𝒴
    have hsum : (fun ω ↦ p ω i (Y ω i)) =
        fun ω ↦ ∑ y : 𝒴, if Y ω i = y then p ω i y else 0 := by
      ext ω
      rw [Finset.sum_eq_single (Y ω i)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    exact Finset.measurable_fun_sum Finset.univ fun y _ ↦
      Measurable.ite (measurableSet_eq_fun (hY_meas i) measurable_const)
        (hp_meas i y) measurable_const
  have hint_post : Integrable (fun ω ↦
      selectiveFCP (postProcessClassif (y₀ ω) (infoSPProc ℐ (p ω) α)) (Y ω)) μ :=
    Integrable.of_bound
      (measurable_selectiveFCP_postProcess_infoSPProc ℐ hdown hp_meas hY_meas α y₀
        hy₀_meas).aestronglyMeasurable
      1 (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]; exact selectiveFCP_le_one _ _)
  have hint_raw := integrable_selectiveFCP_infoSPProc (μ := μ) ℐ α hq_meas hp_true_meas
  rw [selectiveFCR_def, selectiveFCR_def]
  exact integral_mono hint_post hint_raw fun ω ↦ selectiveFCP_postProcessClassif_le (y₀ ω) _ _

end Helpers

/-! ### 2. Theorem `thm-gen-basic`: `InfoSP` FCR control (Section F.1) -/

section InfoSPFCR

/-- Full-calibrated `InfoSP` FCR control under exchangeability: for `m > 0`,
permutation-invariant score `S` with a.s. no ties, exchangeable sample `(X, Y)`, downward-closed
informative collection `ℐ`, target level `α ∈ [0, 1)`, and measurable adjusted `p`-values, `InfoSP`
controls the FCR at level `α`. -/
theorem infoSP_fullCalib_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : {w : FullCalibCondSpace n 𝒴 i //
          w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j)) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_cases hne : ℐ.Nonempty
  · have hempty : ∅ ∈ ℐ := empty_mem_of_nonempty_downward hdown hne
    let ℬ : Fin m → Type _ := fun i ↦
      {w : FullCalibCondSpace n 𝒴 i // w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i}
    let 𝒲 := Sigma ℬ
    let W' : Fin m → Ω → 𝒲 := fun i ω ↦ ⟨i, ⟨fullCalibW S (X ω) (Y ω) i, Set.mem_range_self ω⟩⟩
    let Ψ' : Fin m → ℝ → 𝒲 → Fin m → 𝒴 → ℝ := fun i u w j y ↦
      match w with
      | ⟨r, b⟩ => if h : r = i then fullCalibPsi n i u (h ▸ b).1 j y else 0
    have hW'_meas : ∀ i : Fin m, Measurable (W' i) := fun i ↦
      (measurable_sigmaMk i).comp (measurable_fullCalibW S X Y hS_meas hXY_meas i).subtype_mk
    have hp_meas : ∀ i : Fin m, Measurable fun ω ↦ fullCalibP S (X ω) (Y ω) i (Y ω (testIdx i)) :=
      fun i ↦ measurable_fullCalibP_true S X Y hS_meas hXY_meas i
    have hmodel : IsGeneralPValueModel (fun ω ↦ fullCalibP S (X ω) (Y ω))
        (fun ω i ↦ Y ω (testIdx i)) W' Ψ' μ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        have hrep := fullCalibP_ae_eq_fullCalibPsi S X Y i
          (hinj.mono fun _ hω ↦ hω.comp (fullCalibEmb n m i).injective)
        filter_upwards [hrep] with ω hω j hji y
        have htest : testIdx (n := n) (m := m) i = Fin.natAdd n i := rfl
        rw [htest]
        simpa [W', Ψ'] using hω j hji y
      · intro i w j _ y
        rcases w with ⟨r, b⟩
        by_cases hri : r = i
        · subst hri
          simpa [Ψ'] using fullCalibPsi_mono n r b.1 j y
        · simp only [Ψ', hri, ↓reduceDIte]
          exact fun _ _ _ _ _ ↦ le_rfl
      · intro i w u hu j _ y
        rcases w with ⟨r, b⟩
        by_cases hri : r = i
        · subst hri
          simpa [Ψ'] using fullCalibPsi_mem_Icc n r hu b.1 j y
        · simp only [Ψ', hri, ↓reduceDIte]
          exact ⟨le_rfl, zero_le_one⟩
      · intro i
        refine IsCondSuperUniform.of_indepFun (hp_meas i) (hW'_meas i) ?_ ?_
        · exact indepFun_sigma_subtype (β := ℬ)
            (indepFun_fullCalibP_fullCalibW S X Y hS_meas hXY_meas hS_inv h_exch hinj i)
            i _ (fun ω ↦ Set.mem_range_self ω) id measurable_id
        · exact fun _ ht ↦ fullCalibP_superUniform S X Y hS_meas hXY_meas hS_inv h_exch hinj i ht
    have hconc : IsConcordantSel (fun p : Fin m → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) :=
      isConcordantSel_infoSPSelection ℐ hα0 hdown hempty
    have hsmin_meas : ∀ i : Fin m, Measurable fun x : ℝ × 𝒲 ↦
        selMinCard (fun p : Fin m → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) i (Ψ' i x.1 x.2) := by
      intro i
      have h_eq : (fun x : ℝ × 𝒲 ↦
          selMinCard (fun p : Fin m → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) i (Ψ' i x.1 x.2)) =
          fun x ↦ stepUpLeaveOneOutCount (bhThreshold (Fin m) α)
            (fun j ↦ if j = i then 0 else adjustedPValue ℐ (Ψ' i x.1 x.2 j)) i := by
        funext x
        rw [selMinCard_infoSPSelection_eq_leaveOneOut ℐ hα0 hempty i]
        exact stepUpLeaveOneOutCount_congr (bhThreshold (Fin m) α) fun j hji ↦ by simp [hji]
      rw [h_eq]
      refine measurable_stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (fun j ↦ ?_) i
      by_cases hj : j = i
      · simp [hj, measurable_const]
      · simp only [hj, ↓reduceIte]
        let f : Fin (n + 1) → 𝒲 → ℝ := fun k w ↦
          match w with
          | ⟨r, b⟩ => if h : r = i then
              adjustedPValue ℐ
                (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (h ▸ b).1 j)
            else adjustedPValue ℐ (fun _ ↦ 0)
        have hf_eq : (fun x : ℝ × 𝒲 ↦ adjustedPValue ℐ (Ψ' i x.1 x.2 j)) =
            fun x ↦ f (descRankIdx n x.1) x.2 := by
          funext ⟨u, ⟨r, b⟩⟩
          by_cases hri : r = i
          · subst hri
            simp only [Ψ', f, ↓reduceDIte]
            congr 1
            funext y
            change (if h : j = r then u else conformalRankTerm b.1.1 u (b.1.2 ⟨j, h⟩ y)) =
              if h : j = r then (((descRankIdx n u).1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
              else conformalRankTerm b.1.1
                ((((descRankIdx n u).1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (b.1.2 ⟨j, h⟩ y)
            simp only [hj, ↓reduceDIte]
            exact conformalRankTerm_eq_grid_local _ _ _
          · simp [Ψ', f, hri]
        rw [hf_eq]
        refine measurable_comp_descRankIdx n fun k ↦ measurable_sigma fun r ↦ ?_
        by_cases hri : r = i
        · subst hri
          simpa [f] using hΨ_meas r j hj k
        · simp [f, hri, measurable_const]
    have hfcr_eq :
        selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
          (fun ω i ↦ Y ω (testIdx i)) =
        selectiveFCR μ (fun ω ↦ generalBYProc (fun p ↦ infoSPSelection ℐ p α) α
          (fullCalibP S (X ω) (Y ω))) (fun ω i ↦ Y ω (testIdx i)) := by
      rw [selectiveFCR_def, selectiveFCR_def]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      exact (selectiveFCP_generalBYProc_infoSPSelection_eq ℐ hα0 hempty
        (fullCalibP S (X ω) (Y ω)) (fun i ↦ Y ω (testIdx i))).symm
    rw [hfcr_eq]
    exact generalBY_fcr_le hα0 hmodel hconc hp_meas
      (ae_of_all μ fun ω j y ↦ fullCalibratedPValue_mem_Icc _ _ _ _ _)
      hW'_meas (measurable_bhRejectionSet α hq_meas).aemeasurable hsmin_meas
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hzero : (fun ω ↦ selectiveFCP (infoSPProc ∅ (fullCalibP S (X ω) (Y ω)) α)
        (fun i ↦ Y ω (testIdx i))) = fun _ ↦ 0 := by
      ext ω
      exact selectiveFCP_of_sel_empty _
        (infoSPSelection_empty_eq_empty (fullCalibP S (X ω) (Y ω)) hα0 hα1) _
    rw [selectiveFCR_def, hzero, integral_zero]
    exact hα0

/-- Classification (`[Finite 𝒴]`) specialization of `infoSP_fullCalib_fcr_le`: all adjusted
`p`-value measurability obligations hold automatically. -/
theorem infoSP_fullCalib_fcr_le_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  infoSP_fullCalib_fcr_le hm hS_inv hS_meas hXY_meas h_exch hinj ℐ hdown hα0 hα1
    (fun j ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_fullCalibP S X Y hS_meas hXY_meas j y)
    (fun _ _ hj k ↦ measurable_adjustedPValue_fullCalibPsi_of_finite ℐ hdown hj
      (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))

/-- Regression (`IsIntervalDownwardClosed`) variant of `infoSP_fullCalib_fcr_le` on `𝒴 = ℝ` when
all score sublevel sets `{y | S X_all y x ≤ s}` are `OrdConnected`. -/
theorem infoSP_fullCalib_fcr_le_of_intervalDownward {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → ℝ → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hS_ord : ∀ X_all x s, {y : ℝ | S X_all y x ≤ s}.OrdConnected)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set ℝ)) (hdown : IsIntervalDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : {w : FullCalibCondSpace n ℝ i //
          w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j)) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  let ℐ' : Set (Set ℝ) := {C : Set ℝ | ∃ C₀ ∈ ℐ, C₀.OrdConnected ∧ C ⊆ C₀}
  have hdown' : IsDownwardClosed ℐ' := fun _ _ hsub ⟨C₀, hC₀, hord₀, hsub₀⟩ ↦
    ⟨C₀, hC₀, hord₀, hsub.trans hsub₀⟩
  have hadj_eq : ∀ p : ℝ → ℝ, (∀ t ∈ Set.Ioc (0 : ℝ) 1, (conformalPredSet p t).OrdConnected) →
      adjustedPValue ℐ' p = adjustedPValue ℐ p := by
    intro p hord_p
    classical
    have hmem_iff : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        conformalPredSet p t ∈ ℐ' ↔ conformalPredSet p t ∈ ℐ :=
      fun t ht ↦ ⟨fun ⟨C₀, hC₀, hord₀, hsub₀⟩ ↦ hdown hord₀ (hord_p t ht) hsub₀ hC₀,
        fun hmem ↦ ⟨conformalPredSet p t, hmem, hord_p t ht, Subset.rfl⟩⟩
    rw [adjustedPValue_def, adjustedPValue_def]
    have hset : {t ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p t ∈ ℐ'} =
        {t ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p t ∈ ℐ} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun ht ↦ hmem_iff t ht
    simp only [hset]
  have hord_full : ∀ ω j, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (conformalPredSet (fullCalibP S (X ω) (Y ω) j) t).OrdConnected := by
    intro ω j t _
    rw [conformalPredSet_def]
    refine ordConnected_preimage_anti_of_score (hS_ord (X ω) (X ω (Fin.natAdd n j)))
      (fun y₁ y₂ h ↦ ?_) t
    exact fullCalibratedPValue_anti_score _ _ _ h
  have hord_psi : ∀ i j : Fin m, j ≠ i → ∀ (w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i}) (u : ℝ) (t : ℝ),
      t ∈ Set.Ioc (0 : ℝ) 1 → (conformalPredSet (fullCalibPsi n i u w.1 j) t).OrdConnected := by
    intro i j hj ⟨w, ω₀, hω₀⟩ u t _
    have hw2 : w.2 ⟨j, hj⟩ = fun y ↦ S (X ω₀) y (X ω₀ (Fin.natAdd n j)) := by
      rw [← hω₀]; rfl
    have h_eq : fullCalibPsi n i u w j =
        fun y ↦ conformalRankTerm w.1 u (S (X ω₀) y (X ω₀ (Fin.natAdd n j))) := by
      funext y
      change (if h : j = i then u else conformalRankTerm w.1 u (w.2 ⟨j, h⟩ y)) = _
      simp only [hj, ↓reduceDIte, hw2]
    rw [conformalPredSet_def, h_eq]
    refine ordConnected_preimage_anti_of_score (hS_ord (X ω₀) (X ω₀ (Fin.natAdd n j)))
      (fun y₁ y₂ h ↦ ?_) t
    exact conformalRankTerm_anti_score w.1 u h
  have hq_eq : ∀ ω j, adjustedPValue ℐ' (fullCalibP S (X ω) (Y ω) j) =
      adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j) :=
    fun ω j ↦ hadj_eq _ (hord_full ω j)
  have hproc_eq : ∀ ω, infoSPProc ℐ' (fullCalibP S (X ω) (Y ω)) α =
      infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α := by
    intro ω
    have hsel : infoSPSelection ℐ' (fullCalibP S (X ω) (Y ω)) α =
        infoSPSelection ℐ (fullCalibP S (X ω) (Y ω)) α := by
      simp only [infoSPSelection_def, hq_eq]
    have hthr : infoSPThreshold ℐ' (fullCalibP S (X ω) (Y ω)) α =
        infoSPThreshold ℐ (fullCalibP S (X ω) (Y ω)) α := by
      simp only [infoSPThreshold_def, hsel]
    change SelectivePredSet.mk (infoSPSelection ℐ' (fullCalibP S (X ω) (Y ω)) α)
        (fun i ↦ conformalPredSet (fullCalibP S (X ω) (Y ω) i)
          (infoSPThreshold ℐ' (fullCalibP S (X ω) (Y ω)) α)) =
      SelectivePredSet.mk (infoSPSelection ℐ (fullCalibP S (X ω) (Y ω)) α)
        (fun i ↦ conformalPredSet (fullCalibP S (X ω) (Y ω) i)
          (infoSPThreshold ℐ (fullCalibP S (X ω) (Y ω)) α))
    rw [hsel, hthr]
  simp_rw [← hproc_eq]
  refine infoSP_fullCalib_fcr_le hm hS_inv hS_meas hXY_meas h_exch hinj ℐ' hdown' hα0 hα1
    (fun j ↦ by simpa only [hq_eq] using hq_meas j)
    (fun i j hj k ↦ ?_)
  have hfun : (fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i} ↦
      adjustedPValue ℐ' (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j)) =
      fun w ↦ adjustedPValue ℐ
        (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j) :=
    funext fun w ↦ hadj_eq _ (hord_psi i j hj w _)
  rw [hfun]
  exact hΨ_meas i j hj k

/-- i.i.d. specialization of `infoSP_fullCalib_fcr_le`. -/
theorem infoSP_fullCalib_iid_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : {w : FullCalibCondSpace n 𝒴 i //
          w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j)) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  infoSP_fullCalib_fcr_le hm hS_inv hS_meas hXY_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident)
    hinj ℐ hdown hα0 hα1 hq_meas hΨ_meas

/-- Classification (`[Finite 𝒴]`) i.i.d. specialization of `infoSP_fullCalib_fcr_le_of_finite`. -/
theorem infoSP_fullCalib_iid_fcr_le_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  infoSP_fullCalib_fcr_le_of_finite hm hS_inv hS_meas hXY_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident) hinj ℐ hdown hα0 hα1

/-- Post-processed classification variant of `infoSP_fullCalib_fcr_le_of_finite`: replacing empty
prediction sets via `postProcessClassif` preserves FCR control at level `α`. -/
theorem infoSP_postProcessClassif_fullCalib_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y₀ : Ω → Fin m → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassif (y₀ ω) (infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  have hY_meas : ∀ i : Fin m, Measurable fun ω ↦ Y ω (testIdx i) := fun i ↦
    measurable_snd.comp ((measurable_pi_apply (testIdx i)).comp hXY_meas)
  have hpost := infoSP_postProcess_le_raw (μ := μ) ℐ hdown
    (fun j y ↦ measurable_fullCalibP S X Y hS_meas hXY_meas j y) hY_meas α y₀ hy₀_meas
  exact hpost.trans (infoSP_fullCalib_fcr_le_of_finite hm hS_inv hS_meas hXY_meas h_exch hinj
    ℐ hdown hα0 hα1)

/-- Class-calibrated `InfoSP` FCR control in the class-conditional model: for `m > 0`, deterministic
labels `Y`, class-exchangeable covariates `X`, permutation-invariant score `S` with a.s. no ties,
downward-closed `ℐ`, target level `α ∈ [0, 1)`, and measurable adjusted `p`-values, `InfoSP`
with class-calibrated `p`-values controls the FCR at level `α`. -/
theorem infoSP_classCalib_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (classCalibP S (X ω) Y j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (classCalibCard Y i + 1),
      Measurable fun w : {w : ClassCalibCondSpace Y i //
          w ∈ Set.range fun ω ↦ classCalibW S (X ω) Y i} ↦
        adjustedPValue ℐ (classCalibPsi Y i
          (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)) w.1 j)) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (classCalibP S (X ω) Y) α)
      (fun _ i ↦ Y (testIdx i)) ≤ α := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_cases hne : ℐ.Nonempty
  · have hempty : ∅ ∈ ℐ := empty_mem_of_nonempty_downward hdown hne
    let ℬ : Fin m → Type _ := fun i ↦
      {w : ClassCalibCondSpace Y i // w ∈ Set.range fun ω ↦ classCalibW S (X ω) Y i}
    let 𝒲 := Sigma ℬ
    let W' : Fin m → Ω → 𝒲 := fun i ω ↦ ⟨i, ⟨classCalibW S (X ω) Y i, Set.mem_range_self ω⟩⟩
    let Ψ' : Fin m → ℝ → 𝒲 → Fin m → 𝒴 → ℝ := fun i u w j y ↦
      match w with
      | ⟨r, b⟩ => if h : r = i then classCalibPsi Y i u (h ▸ b).1 j y else 0
    have hW'_meas : ∀ i : Fin m, Measurable (W' i) := fun i ↦
      (measurable_sigmaMk i).comp (measurable_classCalibW S X Y hS_meas hX_meas i).subtype_mk
    have hp_meas : ∀ i : Fin m, Measurable fun ω ↦ classCalibP S (X ω) Y i (Y (testIdx i)) :=
      fun i ↦ measurable_classCalibP S X Y hS_meas hX_meas i (Y (Fin.natAdd n i))
    have hinj_class : ∀ i : Fin m, ∀ᵐ ω ∂μ, Function.Injective (classCalibScores S (X ω) Y i) :=
      fun i ↦ hinj.mono fun _ hω _ _ heq ↦ (classCalibEmb Y i).injective (hω (by
        have h1 : ∀ k, Y (classCalibEmb Y i k) = Y (Fin.natAdd n i) := by
          intro k
          induction k using Fin.lastCases with
          | last =>
            change Y (Fin.lastCases (Fin.natAdd n i) _ (Fin.last _)) = Y (Fin.natAdd n i)
            rw [Fin.lastCases_last]
          | cast l =>
            change Y (Fin.lastCases (Fin.natAdd n i)
              (fun r ↦ Fin.castAdd m ((classCalibSet Y i).equivFin.symm r).1)
              (Fin.castSucc l)) = Y (Fin.natAdd n i)
            rw [Fin.lastCases_castSucc]
            have hmem : ((classCalibSet Y i).equivFin.symm l).1 ∈
                @Finset.filter (Fin n) (fun j : Fin n ↦ Y (Fin.castAdd m j) = Y (Fin.natAdd n i))
                  (Classical.decPred _) Finset.univ :=
              ((classCalibSet Y i).equivFin.symm l).2
            exact (Finset.mem_filter.mp hmem).2
        change S (X _) (Y (classCalibEmb Y i _)) (X _ (classCalibEmb Y i _)) =
          S (X _) (Y (classCalibEmb Y i _)) (X _ (classCalibEmb Y i _))
        rw [h1, h1]
        exact heq))
    have hmodel : IsGeneralPValueModel (fun ω ↦ classCalibP S (X ω) Y)
        (fun _ i ↦ Y (testIdx i)) W' Ψ' μ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        filter_upwards [classCalibP_ae_eq_classCalibPsi S X Y i (hinj_class i)] with ω hω j hji y
        have htest : testIdx (n := n) (m := m) i = Fin.natAdd n i := rfl
        rw [htest]
        simpa [W', Ψ'] using hω j hji y
      · intro i w j _ y
        rcases w with ⟨r, b⟩
        by_cases hri : r = i
        · subst hri
          simpa [Ψ'] using classCalibPsi_mono Y r b.1 j y
        · simp only [Ψ', hri, ↓reduceDIte]
          exact fun _ _ _ _ _ ↦ le_rfl
      · intro i w u hu j _ y
        rcases w with ⟨r, b⟩
        by_cases hri : r = i
        · subst hri
          rcases b with ⟨_, ω₀, rfl⟩
          simpa [Ψ'] using classCalibPsi_classCalibW_mem_Icc S (X ω₀) Y r hu j y
        · simp only [Ψ', hri, ↓reduceDIte]
          exact ⟨le_rfl, zero_le_one⟩
      · intro i
        refine IsCondSuperUniform.of_indepFun (hp_meas i) (hW'_meas i) ?_ ?_
        · exact indepFun_sigma_subtype (β := ℬ)
            (indepFun_classCalibP_classCalibW S X Y hS_meas hX_meas hS_inv h_exch hinj i)
            i _ (fun ω ↦ Set.mem_range_self ω) id measurable_id
        · exact fun _ ht ↦ classCalibP_superUniform S X Y hS_meas hX_meas hS_inv h_exch hinj i ht
    have hconc : IsConcordantSel (fun p : Fin m → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) :=
      isConcordantSel_infoSPSelection ℐ hα0 hdown hempty
    have hsmin_meas : ∀ i : Fin m, Measurable fun x : ℝ × 𝒲 ↦
        selMinCard (fun p : Fin m → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) i (Ψ' i x.1 x.2) := by
      intro i
      have h_eq : (fun x : ℝ × 𝒲 ↦
          selMinCard (fun p : Fin m → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) i (Ψ' i x.1 x.2)) =
          fun x ↦ stepUpLeaveOneOutCount (bhThreshold (Fin m) α)
            (fun j ↦ if j = i then 0 else adjustedPValue ℐ (Ψ' i x.1 x.2 j)) i := by
        funext x
        rw [selMinCard_infoSPSelection_eq_leaveOneOut ℐ hα0 hempty i]
        exact stepUpLeaveOneOutCount_congr (bhThreshold (Fin m) α) fun j hji ↦ by simp [hji]
      rw [h_eq]
      refine measurable_stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (fun j ↦ ?_) i
      by_cases hj : j = i
      · simp [hj, measurable_const]
      · simp only [hj, ↓reduceIte]
        let N := classCalibCard Y i
        let f : Fin (N + 1) → 𝒲 → ℝ := fun k w ↦
          match w with
          | ⟨r, b⟩ => if h : r = i then
              adjustedPValue ℐ
                (classCalibPsi Y i (((k.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) (h ▸ b).1 j)
            else adjustedPValue ℐ (fun _ ↦ 0)
        have hf_eq : (fun x : ℝ × 𝒲 ↦ adjustedPValue ℐ (Ψ' i x.1 x.2 j)) =
            fun x ↦ f (descRankIdx N x.1) x.2 := by
          funext ⟨u, ⟨r, b⟩⟩
          by_cases hri : r = i
          · subst hri
            simp only [Ψ', f, ↓reduceDIte]
            congr 1
            funext y
            change (if hj' : j = r then u else if hy : y = Y (Fin.natAdd n r) then
              conformalRankTerm b.1.1 u (b.1.2.1 ⟨j, hj'⟩) else b.1.2.2 ⟨j, hj'⟩ ⟨y, hy⟩) =
              if hj' : j = r then _ else if hy : y = Y (Fin.natAdd n r) then
                conformalRankTerm b.1.1 (((descRankIdx N u).1 + 1 : ℕ) / ((N + 1 : ℕ) : ℝ))
                  (b.1.2.1 ⟨j, hj'⟩) else b.1.2.2 ⟨j, hj'⟩ ⟨y, hy⟩
            simp only [hj, ↓reduceDIte]
            split_ifs
            · exact conformalRankTerm_eq_grid_local _ _ _
            · rfl
          · simp [Ψ', f, hri]
        rw [hf_eq]
        refine measurable_comp_descRankIdx N fun k ↦ measurable_sigma fun r ↦ ?_
        by_cases hri : r = i
        · subst hri
          simpa [f] using hΨ_meas r j hj k
        · simp [f, hri, measurable_const]
    have hfcr_eq :
        selectiveFCR μ (fun ω ↦ infoSPProc ℐ (classCalibP S (X ω) Y) α)
          (fun _ i ↦ Y (testIdx i)) =
        selectiveFCR μ (fun ω ↦ generalBYProc (fun p ↦ infoSPSelection ℐ p α) α
          (classCalibP S (X ω) Y)) (fun _ i ↦ Y (testIdx i)) := by
      rw [selectiveFCR_def, selectiveFCR_def]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      exact (selectiveFCP_generalBYProc_infoSPSelection_eq ℐ hα0 hempty
        (classCalibP S (X ω) Y) (fun i ↦ Y (testIdx i))).symm
    rw [hfcr_eq]
    exact generalBY_fcr_le hα0 hmodel hconc hp_meas
      (ae_of_all μ fun ω j y ↦ classCalibratedPValue_mem_Icc _ _ _ _ _)
      hW'_meas (measurable_bhRejectionSet α hq_meas).aemeasurable hsmin_meas
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hzero : (fun ω ↦ selectiveFCP (infoSPProc ∅ (classCalibP S (X ω) Y) α)
        (fun i ↦ Y (testIdx i))) = fun _ ↦ 0 := by
      ext ω
      exact selectiveFCP_of_sel_empty _
        (infoSPSelection_empty_eq_empty (classCalibP S (X ω) Y) hα0 hα1) _
    rw [selectiveFCR_def, hzero, integral_zero]
    exact hα0

/-- Classification (`[Finite 𝒴]`) specialization of `infoSP_classCalib_fcr_le`: all adjusted
`p`-value measurability obligations hold automatically. -/
theorem infoSP_classCalib_fcr_le_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (classCalibP S (X ω) Y) α)
      (fun _ i ↦ Y (testIdx i)) ≤ α :=
  infoSP_classCalib_fcr_le hm hS_inv hS_meas hX_meas Y h_exch hinj ℐ hdown hα0 hα1
    (fun j ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_classCalibP S X Y hS_meas hX_meas j y)
    (fun i _ hj k ↦ measurable_adjustedPValue_classCalibPsi_of_finite Y ℐ hdown hj
      (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)))

/-- Post-processed classification variant of `infoSP_classCalib_fcr_le_of_finite`. -/
theorem infoSP_postProcessClassif_classCalib_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y₀ : Ω → Fin m → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassif (y₀ ω) (infoSPProc ℐ (classCalibP S (X ω) Y) α))
      (fun _ i ↦ Y (testIdx i)) ≤ α := by
  have hpost := infoSP_postProcess_le_raw (μ := μ) ℐ hdown
    (fun j y ↦ measurable_classCalibP S X Y hS_meas hX_meas j y)
    (Y := fun _ i ↦ Y (testIdx i)) (fun _ ↦ measurable_const) α y₀ hy₀_meas
  exact hpost.trans (infoSP_classCalib_fcr_le_of_finite hm hS_inv hS_meas hX_meas Y h_exch hinj
    ℐ hdown hα0 hα1)

end InfoSPFCR

/-! ### 3. Corollary: `InfoSP` informative FDR control (Section 3, lines 638--640) -/

section InfoSPFDR

/-- Informative FDR control for full-calibrated `InfoSP`: under the hypotheses of
`infoSP_fullCalib_fcr_le` with `α ∈ (0, 1)`, a.s. right-continuity `IsRightContInformativeAt`,
and measurable null set `⋃₀ ℐ`, the `InfoSP` selection rule controls informative FDR at level `α`.
-/
theorem infoSP_fullCalib_fdr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsU_meas : MeasurableSet (⋃₀ ℐ))
    (hrc : ∀ᵐ ω ∂μ, ∀ i : Fin m, IsRightContInformativeAt ℐ (fullCalibP S (X ω) (Y ω) i))
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : {w : FullCalibCondSpace n 𝒴 i //
          w ∈ Set.range fun ω ↦ fullCalibW S (X ω) (Y ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j)) :
    informativeFDR μ ℐ (fun ω ↦ infoSPSelection ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  have hY_meas : ∀ i : Fin m, Measurable fun ω ↦ Y ω (testIdx i) := fun i ↦
    measurable_snd.comp ((measurable_pi_apply (testIdx i)).comp hXY_meas)
  have hnull_meas : ∀ i : Fin m, MeasurableSet {ω | Y ω (testIdx i) ∉ ⋃₀ ℐ} := fun i ↦
    (hsU_meas.preimage (hY_meas i)).compl
  have hinf : ∀ᵐ ω ∂μ, (infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α).IsInformative ℐ :=
    hrc.mono fun ω hω ↦ infoSPProc_isInformative ℐ _ hα0 hα1 hdown hω
  have hintFDP := integrable_informativeFDP_infoSPSelection (μ := μ) ℐ α hq_meas hnull_meas
  have hintFCP := integrable_selectiveFCP_infoSPProc (μ := μ) ℐ α hq_meas
    (fun i ↦ measurable_fullCalibP_true S X Y hS_meas hXY_meas i)
  exact (informativeFDR_le_selectiveFCR ℐ _ _ hinf hintFDP hintFCP).trans
    (infoSP_fullCalib_fcr_le hm hS_inv hS_meas hXY_meas h_exch hinj ℐ hdown hα0.le hα1
      hq_meas hΨ_meas)

/-- Classification (`[Finite 𝒴]`) specialization of `infoSP_fullCalib_fdr_le`. -/
theorem infoSP_fullCalib_fdr_le_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    informativeFDR μ ℐ (fun ω ↦ infoSPSelection ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  infoSP_fullCalib_fdr_le hm hS_inv hS_meas hXY_meas h_exch hinj ℐ hdown hα0 hα1
    MeasurableSet.of_discrete
    (ae_of_all μ fun _ _ ↦ isRightContInformativeAt_of_finite ℐ _)
    (fun j ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_fullCalibP S X Y hS_meas hXY_meas j y)
    (fun _ _ hj k ↦ measurable_adjustedPValue_fullCalibPsi_of_finite ℐ hdown hj
      (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))

/-- Informative FDR control for class-calibrated `InfoSP`: under the hypotheses of
`infoSP_classCalib_fcr_le` with `α ∈ (0, 1)` and a.s. right-continuity, the `InfoSP` selection rule
controls informative FDR at level `α`. -/
theorem infoSP_classCalib_fdr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hrc : ∀ᵐ ω ∂μ, ∀ i : Fin m, IsRightContInformativeAt ℐ (classCalibP S (X ω) Y i))
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (classCalibP S (X ω) Y j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (classCalibCard Y i + 1),
      Measurable fun w : {w : ClassCalibCondSpace Y i //
          w ∈ Set.range fun ω ↦ classCalibW S (X ω) Y i} ↦
        adjustedPValue ℐ (classCalibPsi Y i
          (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)) w.1 j)) :
    informativeFDR μ ℐ (fun ω ↦ infoSPSelection ℐ (classCalibP S (X ω) Y) α)
      (fun _ i ↦ Y (testIdx i)) ≤ α := by
  have hnull_meas : ∀ i : Fin m, MeasurableSet {ω : Ω | Y (testIdx i) ∉ ⋃₀ ℐ} := fun i ↦ by
    by_cases h : Y (testIdx i) ∉ ⋃₀ ℐ <;> simp [h]
  have hinf : ∀ᵐ ω ∂μ, (infoSPProc ℐ (classCalibP S (X ω) Y) α).IsInformative ℐ :=
    hrc.mono fun ω hω ↦ infoSPProc_isInformative ℐ _ hα0 hα1 hdown hω
  have hintFDP := integrable_informativeFDP_infoSPSelection (μ := μ) ℐ α hq_meas hnull_meas
  have hintFCP := integrable_selectiveFCP_infoSPProc (μ := μ) ℐ α hq_meas
    (fun i ↦ measurable_classCalibP S X Y hS_meas hX_meas i (Y (Fin.natAdd n i)))
  exact (informativeFDR_le_selectiveFCR ℐ _ _ hinf hintFDP hintFCP).trans
    (infoSP_classCalib_fcr_le hm hS_inv hS_meas hX_meas Y h_exch hinj ℐ hdown hα0.le hα1
      hq_meas hΨ_meas)

/-- Classification (`[Finite 𝒴]`) specialization of `infoSP_classCalib_fdr_le`. -/
theorem infoSP_classCalib_fdr_le_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    informativeFDR μ ℐ (fun ω ↦ infoSPSelection ℐ (classCalibP S (X ω) Y) α)
      (fun _ i ↦ Y (testIdx i)) ≤ α :=
  infoSP_classCalib_fdr_le hm hS_inv hS_meas hX_meas Y h_exch hinj ℐ hdown hα0 hα1
    (ae_of_all μ fun _ _ ↦ isRightContInformativeAt_of_finite ℐ _)
    (fun j ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_classCalibP S X Y hS_meas hX_meas j y)
    (fun i _ hj k ↦ measurable_adjustedPValue_classCalibPsi_of_finite Y ℐ hdown hj
      (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)))

end InfoSPFDR

end Papers.arxiv_2403_12295
