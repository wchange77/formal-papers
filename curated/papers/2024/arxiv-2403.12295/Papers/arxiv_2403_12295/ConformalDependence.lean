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

public import PaperLib.Probability.Exchangeability.Randomization
public import PaperLib.Statistics.MultipleTesting.PRDS
public import Papers.arxiv_2403_12295.ConformalSets

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.MeasureTheory.Function.Floor

/-!
# Probabilistic Dependence Structure of Conformal p-Values

Formalizes Section C.3 (Propositions `\label{prop:iidpvalues}`, `\label{prop:condpvalues}` and
Assumption `\label{as:AllAdaptive}`) of Gazin,
Heller, Marandon, and Roquain, *Selecting informative conformal prediction sets with false coverage
rate control* (`arXiv:2403.12295v2`, `GHRM24_Rev.tex`).

## Main declarations

- **Permutation-invariant scores & ranks**: `IsPermInvariantScore`,
  `sortedDesc`, `descRank`, `descRankIdx`,
  `conformalRankTerm`, `sortedDesc_antitone`, `lt_sortedDesc_iff`,
  `sortedDesc_comp_perm`, `measurable_sortedDesc`,
  `measurable_descRank`, `descRank_mem_Icc`,
  `descRank_bijective_of_injective`, `descRankIdx_monotone`,
  `one_add_card_ge_eq_lt_add_card_ge`.
- **Exchangeable rank independence & uniformity**: `exchangeable_descRank_measure_inter`,
  `exchangeable_descRank_indepFun`, `exchangeable_descRank_div_indepFun`,
  `exchangeable_descRank_div_cdf`, `exchangeable_descRank_div_superUniform`,
  `exchangeable_descRank_indepFun_and_uniform`.
- **Full- & class-calibrated conformal $p$-values**: `calIdx`, `testIdx`,
  `fullCalibP`, `fullCalibW`, `fullCalibPsi`,
  `fullCalibPsi_mono`, `fullCalibPsi_mem_Icc`,
  `fullCalibP_ae_eq_fullCalibPsi`, `indepFun_fullCalibP_fullCalibW`,
  `fullCalibP_cdf`, `fullCalibP_superUniform`,
  `IsClassExchangeable`, `isClassExchangeable_of_iIndepFun`,
  `classCalibP`, `classCalibW`, `classCalibPsi`,
  `classCalibPsi_mono`, `classCalibPsi_mem_Icc`,
  `classCalibP_ae_eq_classCalibPsi`, `indepFun_classCalibP_classCalibW`,
  `classCalibP_cdf`, `classCalibP_superUniform`.
- **Measurability helpers & witness**: `measurable_comp_descRankIdx`,
  `measurable_adjustedPValue_of_finite`, `measurable_adjustedPValue_fullCalibPsi`,
  `measurable_adjustedPValue_classCalibPsi`, `conformal_dependence_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{sec:as:generalpvalues}`, `\label{as:AllAdaptive}`: `IsPermInvariantScore`.
- `\label{prop:iidpvalues}`: `fullCalibP`, `fullCalibW`, `fullCalibPsi`, `fullCalibPsi_mono`,
  `fullCalibP_ae_eq_fullCalibPsi`, `indepFun_fullCalibP_fullCalibW`, `fullCalibP_superUniform`.
- `\label{prop:condpvalues}`: `IsClassExchangeable`, `classCalibP`, `classCalibW`, `classCalibPsi`,
  `classCalibPsi_mono`, `classCalibP_ae_eq_classCalibPsi`, `indepFun_classCalibP_classCalibW`,
  `classCalibP_superUniform`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Permutation-invariant scores and descending order statistics / ranks -/

section PermInvariantAndRanks

/-- A covariate-adaptive score `S : (κ → 𝒳) → 𝒴 → 𝒳 → ℝ` is permutation-invariant if permuting
the calibration+test covariate tuple leaves `S X y x` unchanged. -/
def IsPermInvariantScore {κ 𝒳 𝒴 : Type*} (S : (κ → 𝒳) → 𝒴 → 𝒳 → ℝ) : Prop :=
  ∀ (X : κ → 𝒳) (σ : Equiv.Perm κ) (y : 𝒴) (x : 𝒳), S (fun j ↦ X (σ j)) y x = S X y x

theorem isPermInvariantScore_def {κ 𝒳 𝒴 : Type*} (S : (κ → 𝒳) → 𝒴 → 𝒳 → ℝ) :
    IsPermInvariantScore S =
      ∀ (X : κ → 𝒳) (σ : Equiv.Perm κ) (y : 𝒴) (x : 𝒳), S (fun j ↦ X (σ j)) y x = S X y x := rfl

@[simp, grind =]
theorem isPermInvariantScore_iff {κ 𝒳 𝒴 : Type*} (S : (κ → 𝒳) → 𝒴 → 𝒳 → ℝ) :
    IsPermInvariantScore S ↔
      ∀ (X : κ → 𝒳) (σ : Equiv.Perm κ) (y : 𝒴) (x : 𝒳), S (fun j ↦ X (σ j)) y x = S X y x :=
  Iff.rfl

/-- Any non-adaptive score independent of the covariate tuple is permutation-invariant. -/
theorem isPermInvariantScore_const {κ 𝒳 𝒴 : Type*} (s : 𝒴 → 𝒳 → ℝ) :
    IsPermInvariantScore (fun (_ : κ → 𝒳) ↦ s) := fun _ _ _ _ ↦ rfl

/-- Descending order statistics of `V : Fin (N + 1) → ℝ` (`0` is max, `N` is min). -/
noncomputable def sortedDesc {N : ℕ} (V : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  V (Tuple.sort V ⟨N - k.1, by omega⟩)

/-- Descending rank of `V idx` among `V : Fin (N + 1) → ℝ`: `#{k | V idx ≤ V k}`. -/
noncomputable def descRank {N : ℕ} (V : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) : ℕ := by
  classical exact #(Finset.univ.filter fun k : Fin (N + 1) ↦ V idx ≤ V k)

/-- Index into `sortedDesc` for level `u ∈ ℝ`: `min N (⌈u * (N + 1)⌉₊ - 1)`. -/
noncomputable def descRankIdx (N : ℕ) (u : ℝ) : Fin (N + 1) :=
  ⟨min N (⌈u * ((N + 1 : ℕ) : ℝ)⌉₊ - 1), by omega⟩

/-- `sortedDesc V` is antitone (nonincreasing). -/
theorem sortedDesc_antitone {N : ℕ} (V : Fin (N + 1) → ℝ) : Antitone (sortedDesc V) :=
  fun k₁ k₂ hk ↦ Tuple.monotone_sort V
    (show (⟨N - k₂.1, by omega⟩ : Fin (N + 1)) ≤ ⟨N - k₁.1, by omega⟩ from
      by change N - k₂.1 ≤ N - k₁.1; omega)

private theorem card_filter_fin_lt {N : ℕ} (m : ℕ) (hm : m ≤ N + 1) :
    #(Finset.univ.filter fun j : Fin (N + 1) ↦ j.1 < m) = m := by
  rw [Finset.card_bij (fun j _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun a ha ↦ ⟨⟨a, by rw [Finset.mem_range] at ha; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩), Finset.card_range]

private theorem card_filter_fin_ge {N : ℕ} (m : ℕ) (hm : m ≤ N + 1) :
    #(Finset.univ.filter fun j : Fin (N + 1) ↦ m ≤ j.1) = N + 1 - m := by
  have hsum : #(Finset.univ.filter fun j : Fin (N + 1) ↦ j.1 < m) +
      #(Finset.univ.filter fun j : Fin (N + 1) ↦ m ≤ j.1) = N + 1 := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    simp [show ∀ j : Fin (N + 1), (if j.1 < m then 1 else 0) + (if m ≤ j.1 then 1 else 0) = 1
      from fun j ↦ by split_ifs <;> omega]
  have hlt := card_filter_fin_lt (N := N) m hm; omega

/-- Upper-tail characterization of `sortedDesc`: `t < sortedDesc V k ↔ k < #{j | t < V j}`. -/
theorem lt_sortedDesc_iff {N : ℕ} (V : Fin (N + 1) → ℝ) (k : Fin (N + 1)) (t : ℝ) :
    t < sortedDesc V k ↔
      k.1 < #(@Finset.filter (Fin (N + 1)) (fun j ↦ t < V j) (Classical.decPred _)
        Finset.univ) := by
  classical
  let f : Fin (N + 1) → ℝ := V ∘ Tuple.sort V
  rw [show #(Finset.univ.filter fun j : Fin (N + 1) ↦ t < V j) =
      #(Finset.univ.filter fun j : Fin (N + 1) ↦ t < f j) by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp (Tuple.sort V) fun j ↦ if t < V j then (1 : ℕ) else 0).symm]
  change t < f ⟨N - k.1, by omega⟩ ↔ _; constructor
  · intro hlt
    have hle := Finset.card_le_card
      (show (Finset.univ.filter fun j : Fin (N + 1) ↦ N - k.1 ≤ j.1) ⊆
          Finset.univ.filter fun j : Fin (N + 1) ↦ t < f j from fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hlt (Tuple.monotone_sort V
          (show (⟨N - k.1, by omega⟩ : Fin (N + 1)) ≤ j from hj)))
    have hge := card_filter_fin_ge (N := N) (N - k.1) (by omega); have hk := k.2; omega
  · intro hlt; by_contra hle; push Not at hle
    have hle_c := Finset.card_le_card
      (show (Finset.univ.filter fun j : Fin (N + 1) ↦ t < f j) ⊆
          Finset.univ.filter fun j : Fin (N + 1) ↦ N - k.1 + 1 ≤ j.1 from fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; by_contra hnot
        have : f j ≤ f ⟨N - k.1, by omega⟩ := Tuple.monotone_sort V
          (show j ≤ ⟨N - k.1, by omega⟩ from by change j.1 ≤ N - k.1; omega)
        linarith)
    have hge := card_filter_fin_ge (N := N) (N - k.1 + 1) (by omega); have hk := k.2; omega

private theorem eq_of_forall_lt_iff {a b : ℝ} (h : ∀ t : ℝ, t < a ↔ t < b) : a = b :=
  le_antisymm (by by_contra hlt; push Not at hlt; exact lt_irrefl _ ((h b).mp hlt))
    (by by_contra hlt; push Not at hlt; exact lt_irrefl _ ((h a).mpr hlt))

/-- `sortedDesc` is invariant under arbitrary coordinate permutations of `V`. -/
theorem sortedDesc_comp_perm {N : ℕ} (V : Fin (N + 1) → ℝ) (σ : Equiv.Perm (Fin (N + 1))) :
    sortedDesc (fun k ↦ V (σ k)) = sortedDesc V := by
  classical funext k; refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_sortedDesc_iff, lt_sortedDesc_iff, Finset.card_filter, Finset.card_filter,
    Equiv.sum_comp σ fun j ↦ if t < V j then (1 : ℕ) else 0]

/-- If `V : Fin (N + 1) → ℝ` is already antitone, then `sortedDesc V = V`. -/
theorem sortedDesc_of_antitone {N : ℕ} {V : Fin (N + 1) → ℝ} (hV : Antitone V) :
    sortedDesc V = V := by
  classical funext k; refine eq_of_forall_lt_iff fun t ↦ ?_; rw [lt_sortedDesc_iff]; constructor
  · intro hlt; by_contra hle; push Not at hle
    have hle_c := Finset.card_le_card
      (show (Finset.univ.filter fun j : Fin (N + 1) ↦ t < V j) ⊆
          Finset.univ.filter fun j : Fin (N + 1) ↦ j.1 < k.1 from fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; by_contra hge
        have : V j ≤ V k := hV (show k ≤ j from by change k.1 ≤ j.1; omega); linarith)
    have hlt_c := card_filter_fin_lt (N := N) k.1 (by omega); omega
  · intro hlt
    have hle_c := Finset.card_le_card
      (show (Finset.univ.filter fun j : Fin (N + 1) ↦ j.1 < k.1 + 1) ⊆
          Finset.univ.filter fun j : Fin (N + 1) ↦ t < V j from fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hlt (hV (show j ≤ k from by change j.1 ≤ k.1; omega)))
    have hlt_c := card_filter_fin_lt (N := N) (k.1 + 1) (by omega); omega

@[simp]
theorem sortedDesc_idem {N : ℕ} (V : Fin (N + 1) → ℝ) :
    sortedDesc (sortedDesc V) = sortedDesc V := sortedDesc_of_antitone (sortedDesc_antitone V)

/-- Cardinality of `{k | s ≤ sortedDesc V k}` equals cardinality of `{k | s ≤ V k}`. -/
theorem card_filter_le_sortedDesc {N : ℕ} (V : Fin (N + 1) → ℝ) (s : ℝ) :
    #(@Finset.filter (Fin (N + 1)) (fun k ↦ s ≤ sortedDesc V k) (Classical.decPred _) Finset.univ) =
      #(@Finset.filter (Fin (N + 1)) (fun k ↦ s ≤ V k) (Classical.decPred _) Finset.univ) := by
  classical
  let e : Equiv.Perm (Fin (N + 1)) := Fin.revPerm.trans (Tuple.sort V)
  have he : ∀ k : Fin (N + 1), sortedDesc V k = V (e k) := fun k ↦ by
    simp only [sortedDesc, e, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev]
    congr 2; ext; dsimp; omega
  rw [Finset.card_filter, Finset.card_filter]; simp_rw [he]
  exact Equiv.sum_comp e fun k ↦ if s ≤ V k then (1 : ℕ) else 0

/-- Measurability of `sortedDesc : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ)`. -/
theorem measurable_sortedDesc {N : ℕ} : Measurable (sortedDesc (N := N)) := by
  classical
  refine Measurable.of_eval fun k ↦ measurable_of_Ioi fun t ↦ ?_
  rw [show (fun V : Fin (N + 1) → ℝ ↦ sortedDesc V k) ⁻¹' Set.Ioi t =
      {V : Fin (N + 1) → ℝ | k.1 < ∑ j : Fin (N + 1), (if t < V j then (1 : ℕ) else 0)} by
    ext V; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, lt_sortedDesc_iff,
      Finset.card_filter]]
  exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const)

/-- Measurability of `V ↦ descRank V idx`. -/
theorem measurable_descRank {N : ℕ} (idx : Fin (N + 1)) :
    Measurable fun V : Fin (N + 1) → ℝ ↦ descRank V idx := by
  classical
  rw [show (fun V : Fin (N + 1) → ℝ ↦ descRank V idx) =
      fun V ↦ ∑ k : Fin (N + 1), (if V idx ≤ V k then (1 : ℕ) else 0) by
    ext V; simp only [descRank, Finset.card_filter]]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply idx) (measurable_pi_apply k))
      measurable_const measurable_const

/-- `descRank V idx` always lies in `[1, N + 1]`. -/
theorem descRank_mem_Icc {N : ℕ} (V : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) :
    1 ≤ descRank V idx ∧ descRank V idx ≤ N + 1 := by
  classical unfold descRank
  exact ⟨Finset.one_le_card.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_rfl⟩⟩,
    by simpa using Finset.card_filter_le Finset.univ (fun k : Fin (N + 1) ↦ V idx ≤ V k)⟩

/-- `descRank` transforms equivariantly under coordinate permutations. -/
theorem descRank_comp_perm {N : ℕ} (V : Fin (N + 1) → ℝ) (σ : Equiv.Perm (Fin (N + 1)))
    (idx : Fin (N + 1)) : descRank (fun k ↦ V (σ k)) idx = descRank V (σ idx) := by
  classical simp only [descRank, Finset.card_filter]
  exact Equiv.sum_comp σ fun k ↦ if V (σ idx) ≤ V k then (1 : ℕ) else 0

/-- Under injectivity of `V`, `sortedDesc V` is strictly antitone. -/
theorem sortedDesc_strictAnti_of_injective {N : ℕ} {V : Fin (N + 1) → ℝ}
    (hinj : Function.Injective V) : StrictAnti (sortedDesc V) := fun k₁ k₂ hk ↦
  lt_of_le_of_ne (sortedDesc_antitone V hk.le) fun heq ↦ by
    have hval : N - k₂.1 = N - k₁.1 := congrArg Fin.val ((Tuple.sort V).injective (hinj heq))
    have : k₁.1 < k₂.1 := hk; omega

/-- Under injectivity of `V`, `V idx` equals `sortedDesc V` at index `descRank V idx - 1`. -/
theorem sortedDesc_descRank_sub_one_of_injective {N : ℕ} {V : Fin (N + 1) → ℝ}
    (hinj : Function.Injective V) (idx : Fin (N + 1)) :
    sortedDesc V ⟨descRank V idx - 1, by have := (descRank_mem_Icc V idx).2; omega⟩ = V idx := by
  classical
  have hmem := descRank_mem_Icc V idx; set r := descRank V idx
  have hcard_lt : #(Finset.univ.filter fun k : Fin (N + 1) ↦ V idx < V k) = r - 1 := by
    have hpart : (Finset.univ.filter fun k : Fin (N + 1) ↦ V idx ≤ V k) =
        insert idx (Finset.univ.filter fun k : Fin (N + 1) ↦ V idx < V k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp (fun h ↦ hinj h.symm) id,
        fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) le_of_lt⟩
    have hcr : r = #(Finset.univ.filter fun k : Fin (N + 1) ↦ V idx < V k) + 1 := by
      change descRank V idx = _; unfold descRank
      rw [hpart, Finset.card_insert_of_notMem (by simp)]
    omega
  refine le_antisymm ?_ (le_of_forall_lt fun t ht ↦ ?_)
  · by_contra hlt; push Not at hlt
    have h := (lt_sortedDesc_iff V ⟨r - 1, by omega⟩ (V idx)).mp hlt
    change r - 1 < _ at h; rw [hcard_lt] at h; exact lt_irrefl _ h
  · rw [lt_sortedDesc_iff]; change r - 1 < _
    have hle := Finset.card_le_card (s := Finset.univ.filter fun k : Fin (N + 1) ↦ V idx ≤ V k)
      (t := Finset.univ.filter fun k : Fin (N + 1) ↦ t < V k) fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact lt_of_lt_of_le ht hk
    have hcr : r = #(Finset.univ.filter fun k : Fin (N + 1) ↦ V idx ≤ V k) := by
      change descRank V idx = _; unfold descRank; congr! 1
    omega

/-- Under injectivity of `V`, `descRank V` is a bijection from `Fin (N + 1)` onto `[1, N + 1]`. -/
theorem descRank_bijective_of_injective {N : ℕ} {V : Fin (N + 1) → ℝ}
    (hinj : Function.Injective V) :
    ∀ k ∈ Set.Icc (1 : ℕ) (N + 1), ∃! idx : Fin (N + 1), descRank V idx = k := by
  rintro k ⟨hk1, hk2⟩; let idx₀ : Fin (N + 1) := Tuple.sort V ⟨N - (k - 1), by omega⟩
  have hr_eq : descRank V idx₀ = k := by
    have h1 := sortedDesc_descRank_sub_one_of_injective hinj idx₀
    change sortedDesc V ⟨descRank V idx₀ - 1, _⟩ = sortedDesc V ⟨k - 1, by omega⟩ at h1
    have hval := congrArg Fin.val ((sortedDesc_strictAnti_of_injective hinj).injective h1)
    have hmem := descRank_mem_Icc V idx₀; dsimp at hval; omega
  refine ⟨idx₀, hr_eq, fun idx hidx ↦ ?_⟩
  have h1 := sortedDesc_descRank_sub_one_of_injective hinj idx
  have h2 := sortedDesc_descRank_sub_one_of_injective hinj idx₀
  rw [show (⟨descRank V idx - 1, by have := (descRank_mem_Icc V idx).2; omega⟩ : Fin (N + 1)) =
      ⟨descRank V idx₀ - 1, by have := (descRank_mem_Icc V idx₀).2; omega⟩ from
    Fin.ext (by simp [hidx, hr_eq])] at h1
  exact hinj (h1.symm.trans h2)

/-- `descRankIdx N` is monotone on `ℝ`. -/
theorem descRankIdx_monotone (N : ℕ) : Monotone (descRankIdx N) := fun _ _ hu ↦
  min_le_min_left N (Nat.sub_le_sub_right
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))) 1)

/-- At grid points `u = k / (N + 1)` with `1 ≤ k ≤ N + 1`, `descRankIdx N u = ⟨k - 1, _⟩`. -/
theorem descRankIdx_div (N : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) :
    descRankIdx N ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) = ⟨k - 1, by omega⟩ := by
  ext; simp only [descRankIdx, div_mul_cancel₀ _ (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0),
    Nat.ceil_natCast]; omega

/-- Measurability of `descRankIdx N : ℝ → Fin (N + 1)`. -/
theorem measurable_descRankIdx (N : ℕ) : Measurable (descRankIdx N) :=
  (descRankIdx_monotone N).measurable

/-- Key finite-counting identity rewriting the conformal `p`-value numerator in terms of `V`. -/
theorem one_add_card_ge_eq_lt_add_card_ge {N : ℕ} (V : Fin (N + 1) → ℝ) (s : ℝ) :
    1 + #(@Finset.filter (Fin N) (fun j ↦ s ≤ V (Fin.castSucc j)) (Classical.decPred _)
        Finset.univ) =
      (if V (Fin.last N) < s then 1 else 0) +
        #(@Finset.filter (Fin (N + 1)) (fun k ↦ s ≤ V k) (Classical.decPred _) Finset.univ) := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  by_cases h : V (Fin.last N) < s
  · simp [h, not_le.mpr h, add_comm]
  · simp [h, not_lt.mp h, add_comm]

/-- Counting upper-tail cardinality at `Fin.last N` equals `descRank`. -/
theorem one_add_card_ge_last_eq_descRank {N : ℕ} (V : Fin (N + 1) → ℝ) :
    1 + #(@Finset.filter (Fin N) (fun j ↦ V (Fin.last N) ≤ V (Fin.castSucc j))
        (Classical.decPred _) Finset.univ) = descRank V (Fin.last N) := by
  classical
  have h := one_add_card_ge_eq_lt_add_card_ge V (V (Fin.last N))
  simp only [lt_irrefl, ↓reduceIte, zero_add] at h; rw [h]; unfold descRank; congr! 1

/-- Shared monotone conformal rank-reconstruction term. -/
noncomputable def conformalRankTerm {N : ℕ} (v : Fin (N + 1) → ℝ) (u s : ℝ) : ℝ := by
  classical
  exact (((if sortedDesc v (descRankIdx N u) < s then 1 else 0) +
    #(Finset.univ.filter fun k : Fin (N + 1) ↦ s ≤ v k) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)

/-- `conformalRankTerm v · s` is monotone on `ℝ`. -/
theorem conformalRankTerm_mono {N : ℕ} (v : Fin (N + 1) → ℝ) (s : ℝ) :
    Monotone (fun u ↦ conformalRankTerm v u s) := by
  classical
  intro u₁ u₂ hu; refine div_le_div_of_nonneg_right ?_ (by positivity); norm_cast
  refine Nat.add_le_add_right ?_ _
  have hsort := sortedDesc_antitone v (descRankIdx_monotone N hu)
  split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (lt_of_le_of_lt hsort h1) h2;
    exact Nat.zero_le 1; exact le_rfl]

/-- `conformalRankTerm v u s` always lies in `[0, 1]`. -/
theorem conformalRankTerm_mem_Icc {N : ℕ} (v : Fin (N + 1) → ℝ) (u s : ℝ) :
    conformalRankTerm v u s ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold conformalRankTerm; positivity, ?_⟩
  unfold conformalRankTerm; rw [div_le_one (by positivity)]; norm_cast
  split_ifs with hlt
  · let k₀ : Fin (N + 1) := Tuple.sort v ⟨N - (descRankIdx N u).1, by omega⟩
    have hk₀ : k₀ ∉ Finset.univ.filter fun k : Fin (N + 1) ↦ s ≤ v k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hlt
    have hle : #(Finset.univ.filter fun k : Fin (N + 1) ↦ s ≤ v k) ≤ N := by
      simpa [Finset.card_erase_of_mem] using Finset.card_le_card
        (show (Finset.univ.filter fun k : Fin (N + 1) ↦ s ≤ v k) ⊆ Finset.univ.erase k₀ from
          fun k hk ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hk₀ (heq ▸ hk), Finset.mem_univ k⟩)
    omega
  · have hle : #(Finset.univ.filter fun k : Fin (N + 1) ↦ s ≤ v k) ≤ N + 1 := by
      simpa using Finset.card_filter_le Finset.univ (fun k : Fin (N + 1) ↦ s ≤ v k)
    omega

private theorem conformalRankTerm_sortedDesc_eq {N : ℕ} {V : Fin (N + 1) → ℝ}
    (hinj : Function.Injective V) (s : ℝ) :
    conformalRankTerm (sortedDesc V) ((descRank V (Fin.last N) : ℝ) / ((N + 1 : ℕ) : ℝ)) s =
      ((1 + #(@Finset.filter (Fin N) (fun j ↦ s ≤ V (Fin.castSucc j)) (Classical.decPred _)
        Finset.univ) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  classical
  have hmem := descRank_mem_Icc V (Fin.last N)
  have hval : sortedDesc (sortedDesc V)
      (descRankIdx N ((descRank V (Fin.last N) : ℝ) / ((N + 1 : ℕ) : ℝ))) = V (Fin.last N) := by
    rw [sortedDesc_idem, descRankIdx_div N hmem.1 hmem.2,
      sortedDesc_descRank_sub_one_of_injective hinj (Fin.last N)]
  unfold conformalRankTerm; simp only [hval]; congr 1; norm_cast
  rw [card_filter_le_sortedDesc]; exact (one_add_card_ge_eq_lt_add_card_ge V s).symm

private theorem conformalRankTerm_eq_grid {N : ℕ} (v : Fin (N + 1) → ℝ) (u s : ℝ) :
    conformalRankTerm v u s =
      conformalRankTerm v ((((descRankIdx N u).1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) s := by
  have hgrid : descRankIdx N ((((descRankIdx N u).1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) =
      descRankIdx N u := by
    have h := descRankIdx_div N (k := (descRankIdx N u).1 + 1) (by omega)
      (by have := (descRankIdx N u).2; omega)
    ext; simpa using congrArg Fin.val h
  unfold conformalRankTerm; simp only [hgrid]

/-- Measurability of `w ↦ conformalRankTerm (v w) u (s w)`. -/
theorem measurable_conformalRankTerm {𝒲 : Type*} [MeasurableSpace 𝒲] {N : ℕ}
    {v : 𝒲 → Fin (N + 1) → ℝ} {s : 𝒲 → ℝ} (hv : Measurable v) (hs : Measurable s) (u : ℝ) :
    Measurable fun w ↦ conformalRankTerm (v w) u (s w) := by
  classical
  rw [show (fun w ↦ conformalRankTerm (v w) u (s w)) =
      fun w ↦ (((if sortedDesc (v w) (descRankIdx N u) < s w then (1 : ℕ) else 0) +
        ∑ k : Fin (N + 1), (if s w ≤ v w k then (1 : ℕ) else 0) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) by
    ext w; simp only [conformalRankTerm, Finset.card_filter]]
  have h1 : Measurable fun w ↦ if sortedDesc (v w) (descRankIdx N u) < s w then (1 : ℕ) else 0 :=
    Measurable.ite (measurableSet_lt ((measurable_pi_apply _).comp (measurable_sortedDesc.comp hv))
      hs) measurable_const measurable_const
  have h2 : Measurable fun w ↦ ∑ k : Fin (N + 1), (if s w ≤ v w k then (1 : ℕ) else 0) :=
    Finset.measurable_fun_sum _ fun k _ ↦ Measurable.ite
      (measurableSet_le hs ((measurable_pi_apply k).comp hv)) measurable_const measurable_const
  exact ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp (h1.add h2)).div_const _

/-- Embedding sending `castSucc l` to `castAdd m (f l)` and `last N` to `natAdd n i`. -/
def finLastCasesEmb {n m N : ℕ} (i : Fin m) (f : Fin N ↪ Fin n) : Fin (N + 1) ↪ Fin (n + m) where
  toFun := Fin.lastCases (Fin.natAdd n i) (fun l ↦ Fin.castAdd m (f l))
  inj' := fun a b hab ↦ by
    induction a using Fin.lastCases with
    | last => induction b using Fin.lastCases with
      | last => rfl
      | cast l =>
        have h := congrArg Fin.val hab; simp only [Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.val_natAdd, Fin.val_castAdd] at h; omega
    | cast l₁ => induction b using Fin.lastCases with
      | last =>
        have h := congrArg Fin.val hab; simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
          Fin.val_castAdd, Fin.val_natAdd] at h; omega
      | cast l₂ =>
        have h := congrArg Fin.val hab; simp only [Fin.lastCases_castSucc, Fin.val_castAdd] at h
        exact congrArg Fin.castSucc (f.injective (Fin.ext h))

private theorem finLastCasesEmb_last {n m N : ℕ} (i : Fin m) (f : Fin N ↪ Fin n) :
    finLastCasesEmb i f (Fin.last N) = Fin.natAdd n i :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (n + m)) (last := Fin.natAdd n i)
    (cast := fun l ↦ Fin.castAdd m (f l))

private theorem finLastCasesEmb_castSucc {n m N : ℕ} (i : Fin m) (f : Fin N ↪ Fin n) (l : Fin N) :
    finLastCasesEmb i f (Fin.castSucc l) = Fin.castAdd m (f l) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n + m)) (last := Fin.natAdd n i)
    (cast := fun l ↦ Fin.castAdd m (f l)) l

private theorem natAdd_notMem_range_finLastCasesEmb {n m N : ℕ} {i j : Fin m}
    (f : Fin N ↪ Fin n) (hj : j ≠ i) : Fin.natAdd n j ∉ Set.range (finLastCasesEmb i f) := by
  rintro ⟨k, hk⟩; induction k using Fin.lastCases with
  | last =>
    rw [finLastCasesEmb_last] at hk
    have h := congrArg Fin.val hk; simp only [Fin.val_natAdd] at h; exact hj (Fin.ext (by omega))
  | cast l =>
    rw [finLastCasesEmb_castSucc] at hk
    have h := congrArg Fin.val hk; simp only [Fin.val_castAdd, Fin.val_natAdd] at h; omega

end PermInvariantAndRanks

/-! ### 2. Core exchangeable rank independence and uniformity -/

section ExchangeableRankUniformity

private theorem measurableSet_injective_fin {N : ℕ} :
    MeasurableSet {v : Fin (N + 1) → ℝ | Function.Injective v} := by
  rw [show {v : Fin (N + 1) → ℝ | Function.Injective v} = ⋂ i : Fin (N + 1), ⋂ j : Fin (N + 1),
      if i = j then Set.univ else {v : Fin (N + 1) → ℝ | v i ≠ v j} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hinj i j ↦ ?_, fun h i j heq ↦ ?_⟩
    · split_ifs with h; · exact trivial
      · exact fun heq ↦ h (hinj heq)
    · by_contra hne; have h' := h i j
      simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at h'; exact h' heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

variable {Ω 𝒵 : Type*} {N : ℕ} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {μ : Measure Ω}
  {V : Ω → Fin (N + 1) → ℝ} {Z_aux : Ω → 𝒵} (hV : Measurable V) (hZ : Measurable Z_aux)
  (hperm : ∀ σ : Equiv.Perm (Fin (N + 1)),
    Measure.map (fun ω ↦ (fun k ↦ V ω (σ k), Z_aux ω)) μ =
      Measure.map (fun ω ↦ (V ω, Z_aux ω)) μ)
  (hinj : ∀ᵐ ω ∂μ, Function.Injective (V ω))

include hV hZ hperm hinj

/-- Joint factorization of `{descRank (V ω) idx₀ = k}` and `{(sortedDesc (V ω), Z_aux ω) ∈ B}`
for permutation-invariant `(V, Z_aux)` with a.s. no ties in `V`. -/
theorem exchangeable_descRank_measure_inter (idx₀ : Fin (N + 1)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) {B : Set ((Fin (N + 1) → ℝ) × 𝒵)} (hB : MeasurableSet B) :
    μ {ω | descRank (V ω) idx₀ = k ∧ (sortedDesc (V ω), Z_aux ω) ∈ B} =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ {ω | (sortedDesc (V ω), Z_aux ω) ∈ B} := by
  let W : Ω → (Fin (N + 1) → ℝ) × 𝒵 := fun ω ↦ (sortedDesc (V ω), Z_aux ω)
  have hW_meas : Measurable W := (measurable_sortedDesc.comp hV).prodMk hZ
  let Inj : Set Ω := {ω | Function.Injective (V ω)}
  have hInj_meas : MeasurableSet Inj := measurableSet_injective_fin.preimage hV
  have h_eq_idx : ∀ idx : Fin (N + 1),
      μ {ω | descRank (V ω) idx = k ∧ W ω ∈ B} =
        μ {ω | descRank (V ω) idx₀ = k ∧ W ω ∈ B} := fun idx ↦ by
    let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap idx idx₀
    let E : Set ((Fin (N + 1) → ℝ) × 𝒵) :=
      {p | descRank p.1 idx₀ = k ∧ (sortedDesc p.1, p.2) ∈ B}
    have hE_meas : MeasurableSet E :=
      (measurableSet_eq_fun ((measurable_descRank idx₀).comp measurable_fst) measurable_const).inter
        (hB.preimage ((measurable_sortedDesc.comp measurable_fst).prodMk measurable_snd))
    have hVσ_meas : Measurable (fun ω ↦ (fun j ↦ V ω (σ j), Z_aux ω)) :=
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (σ j)).comp hV).prodMk hZ
    have hpre_σ : (fun ω ↦ (fun j ↦ V ω (σ j), Z_aux ω)) ⁻¹' E =
        {ω | descRank (V ω) idx = k ∧ W ω ∈ B} := by
      ext ω; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, descRank_comp_perm,
        sortedDesc_comp_perm, σ, Equiv.swap_apply_right, W]
    rw [← hpre_σ, ← Measure.map_apply hVσ_meas hE_meas, hperm σ,
      Measure.map_apply (hV.prodMk hZ) hE_meas]; rfl
  let A : Fin (N + 1) → Set Ω := fun idx ↦ Inj ∩ {ω | descRank (V ω) idx = k ∧ W ω ∈ B}
  have hA_meas : ∀ idx, MeasurableSet (A idx) := fun idx ↦
    hInj_meas.inter ((measurableSet_eq_fun ((measurable_descRank idx).comp hV)
      measurable_const).inter (hB.preimage hW_meas))
  have hA_disj : Pairwise fun idx₁ idx₂ ↦ Disjoint (A idx₁) (A idx₂) := fun idx₁ idx₂ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, huniq⟩ := descRank_bijective_of_injective h₁.1 k ⟨hk1, hk2⟩
      exact hne ((huniq idx₁ h₁.2.1).trans (huniq idx₂ h₂.2.1).symm)
  have hA_union : (⋃ idx : Fin (N + 1), A idx) = Inj ∩ {ω | W ω ∈ B} := by
    ext ω; simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦
      let ⟨idx, hidx, _⟩ := descRank_bijective_of_injective h1 k ⟨hk1, hk2⟩; ⟨idx, h1, hidx, h3⟩⟩
  have h_ae_eq : ∀ S : Set Ω, μ (Inj ∩ S) = μ S := fun S ↦
    measure_eq_measure_of_null_sdiff Set.inter_subset_right
      (measure_mono_null (show S \ (Inj ∩ S) ⊆ Injᶜ from fun _ hω hIn ↦ hω.2 ⟨hIn, hω.1⟩)
        (ae_iff.mp hinj))
  have hsum : μ {ω | W ω ∈ B} =
      ((N + 1 : ℕ) : ℝ≥0∞) * μ {ω | descRank (V ω) idx₀ = k ∧ W ω ∈ B} := by
    rw [← h_ae_eq {ω | W ω ∈ B}, ← hA_union, measure_iUnion hA_disj hA_meas, tsum_fintype]
    simp_rw [show ∀ idx, μ (A idx) = μ {ω | descRank (V ω) idx₀ = k ∧ W ω ∈ B} from
      fun idx ↦ by rw [h_ae_eq, h_eq_idx idx], Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

private theorem exchangeable_descRank_measure_singleton [IsProbabilityMeasure μ]
    (idx₀ : Fin (N + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) :
    μ ((fun ω ↦ descRank (V ω) idx₀) ⁻¹' {k}) = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hu := exchangeable_descRank_measure_inter hV hZ hperm hinj idx₀ hk1 hk2 MeasurableSet.univ
  change μ {ω | descRank (V ω) idx₀ = k} = _
  simpa only [Set.mem_univ, and_true, Set.ofPred_true, measure_univ, mul_one] using hu

/-- The descending rank `descRank (V ω) idx₀` is independent of `(sortedDesc (V ω), Z_aux ω)`. -/
theorem exchangeable_descRank_indepFun [IsProbabilityMeasure μ] (idx₀ : Fin (N + 1)) :
    IndepFun (fun ω ↦ descRank (V ω) idx₀) (fun ω ↦ (sortedDesc (V ω), Z_aux ω)) μ := by
  classical
  let R : Ω → ℕ := fun ω ↦ descRank (V ω) idx₀
  let W : Ω → (Fin (N + 1) → ℝ) × 𝒵 := fun ω ↦ (sortedDesc (V ω), Z_aux ω)
  have hR_meas : Measurable R := (measurable_descRank idx₀).comp hV
  have hW_meas : Measurable W := (measurable_sortedDesc.comp hV).prodMk hZ
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ hB
  let S : Finset ℕ := (Finset.Icc 1 (N + 1)).filter (· ∈ A)
  have hR_decomp : R ⁻¹' A = ⋃ k ∈ S, R ⁻¹' {k} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, S, Finset.mem_filter,
      Finset.mem_Icc]
    exact ⟨fun hA ↦ ⟨R ω, ⟨descRank_mem_Icc (V ω) idx₀, hA⟩, rfl⟩, fun ⟨_, ⟨_, hkA⟩, h⟩ ↦ h ▸ hkA⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) fun k ↦ R ⁻¹' {k} := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h_inter_eq : μ (R ⁻¹' A ∩ W ⁻¹' B) =
      (#S : ℝ≥0∞) * (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ (W ⁻¹' B)) := by
    rw [hR_decomp, Set.iUnion₂_inter, measure_biUnion_finset
      (fun k₁ hk₁ k₂ hk₂ hne ↦ (hdisj hk₁ hk₂ hne).mono Set.inter_subset_left
        Set.inter_subset_left)
      (fun k _ ↦ ((measurableSet_singleton k).preimage hR_meas).inter (hB.preimage hW_meas)),
      Finset.sum_congr rfl fun k hk ↦ by
        have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        exact exchangeable_descRank_measure_inter hV hZ hperm hinj idx₀ hkI.1 hkI.2 hB,
      Finset.sum_const, nsmul_eq_mul]; rfl
  have hA_eq : μ (R ⁻¹' A) = (#S : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hR_decomp, measure_biUnion_finset hdisj
      (fun k _ ↦ (measurableSet_singleton k).preimage hR_meas),
      Finset.sum_congr rfl fun k hk ↦ by
        have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        exact exchangeable_descRank_measure_singleton hV hZ hperm hinj idx₀ hkI.1 hkI.2,
      Finset.sum_const, nsmul_eq_mul]
  rw [h_inter_eq, hA_eq, mul_assoc]

/-- The normalized descending rank is independent of `(sortedDesc (V ω), Z_aux ω)`. -/
theorem exchangeable_descRank_div_indepFun [IsProbabilityMeasure μ] (idx₀ : Fin (N + 1)) :
    IndepFun (fun ω ↦ (descRank (V ω) idx₀ : ℝ) / ((N + 1 : ℕ) : ℝ))
      (fun ω ↦ (sortedDesc (V ω), Z_aux ω)) μ :=
  (exchangeable_descRank_indepFun hV hZ hperm hinj idx₀).comp
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) / ((N + 1 : ℕ) : ℝ))) measurable_id

/-- Exact discrete uniform CDF of the normalized descending rank on `[0, 1]`. -/
theorem exchangeable_descRank_div_cdf [IsProbabilityMeasure μ] (idx₀ : Fin (N + 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (descRank (V ω) idx₀ : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} =
      (Nat.floor (t * ((N + 1 : ℕ) : ℝ)) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  let R : Ω → ℕ := fun ω ↦ descRank (V ω) idx₀
  have hR_meas : Measurable R := (measurable_descRank idx₀).comp hV
  let M : ℕ := Nat.floor (t * ((N + 1 : ℕ) : ℝ))
  have hM_le : M ≤ N + 1 := Nat.floor_le_of_le
    (by have := mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (α := ℝ) (N + 1)); linarith)
  have hset : {ω | (R ω : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} = ⋃ k ∈ Finset.Icc 1 M, R ⁻¹' {k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_Icc]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos, ← Nat.le_floor_iff (mul_nonneg ht.1 hpos.le)]
    exact ⟨fun hle ↦ ⟨R ω, ⟨(descRank_mem_Icc (V ω) idx₀).1, hle⟩, rfl⟩,
      fun ⟨_, ⟨_, hkM⟩, h⟩ ↦ h ▸ hkM⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) fun k ↦ R ⁻¹' {k} := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hmeas_eq : μ {ω | (R ω : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} =
      (M : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hset, measure_biUnion_finset hdisj (fun k _ ↦ (measurableSet_singleton k).preimage hR_meas),
      Finset.sum_congr rfl fun k hk ↦ exchangeable_descRank_measure_singleton hV hZ hperm hinj idx₀
        (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hM_le),
      Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
  change μ.real {ω | (R ω : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} = (M : ℝ) / ((N + 1 : ℕ) : ℝ)
  rw [Measure.real, hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Super-uniformity of the normalized descending rank on `[0, 1]`. -/
theorem exchangeable_descRank_div_superUniform [IsProbabilityMeasure μ] (idx₀ : Fin (N + 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (descRank (V ω) idx₀ : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} ≤ t := by
  rw [exchangeable_descRank_div_cdf hV hZ hperm hinj idx₀ ht]
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg ht.1 (by positivity)))

/-- Bundled exchangeable rank independence and uniformity theorem at `Fin.last N`. -/
theorem exchangeable_descRank_indepFun_and_uniform [IsProbabilityMeasure μ] :
    IndepFun (fun ω ↦ descRank (V ω) (Fin.last N)) (fun ω ↦ (sortedDesc (V ω), Z_aux ω)) μ ∧
      IndepFun (fun ω ↦ (descRank (V ω) (Fin.last N) : ℝ) / ((N + 1 : ℕ) : ℝ))
        (fun ω ↦ (sortedDesc (V ω), Z_aux ω)) μ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        μ.real {ω | (descRank (V ω) (Fin.last N) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} =
          (Nat.floor (t * ((N + 1 : ℕ) : ℝ)) : ℝ) / ((N + 1 : ℕ) : ℝ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        μ.real {ω | (descRank (V ω) (Fin.last N) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ t} ≤ t) :=
  ⟨exchangeable_descRank_indepFun hV hZ hperm hinj (Fin.last N),
    exchangeable_descRank_div_indepFun hV hZ hperm hinj (Fin.last N),
    fun _ ht ↦ exchangeable_descRank_div_cdf hV hZ hperm hinj (Fin.last N) ht,
    fun _ ht ↦ exchangeable_descRank_div_superUniform hV hZ hperm hinj (Fin.last N) ht⟩

end ExchangeableRankUniformity

/-! ### 3. Full-calibrated conformal p-values (exchangeable model) -/

section FullCalibratedDependence

/-- Calibration index embedding `Fin n → Fin (n + m)`. -/
def calIdx {n m : ℕ} (j : Fin n) : Fin (n + m) := Fin.castAdd m j

/-- Test index embedding `Fin m → Fin (n + m)`. -/
def testIdx {n m : ℕ} (i : Fin m) : Fin (n + m) := Fin.natAdd n i

/-- Embedding of the `n` calibration indices together with test index `i` into `Fin (n + m)`. -/
def fullCalibEmb (n m : ℕ) (i : Fin m) : Fin (n + 1) ↪ Fin (n + m) :=
  finLastCasesEmb i (Function.Embedding.refl (Fin n))

/-- Conditioning space type for full-calibrated conformal `p`-values. -/
abbrev FullCalibCondSpace (n : ℕ) {m : ℕ} (𝒴 : Type*) (i : Fin m) : Type _ :=
  (Fin (n + 1) → ℝ) × ({j : Fin m // j ≠ i} → 𝒴 → ℝ)

/-- Monotone reconstruction map `Ψ(u, w)` for full-calibrated `p`-values. -/
noncomputable def fullCalibPsi (n : ℕ) {m : ℕ} {𝒴 : Type*} (i : Fin m) (u : ℝ)
    (w : FullCalibCondSpace n 𝒴 i) (j : Fin m) (y : 𝒴) : ℝ :=
  if h : j = i then u else conformalRankTerm w.1 u (w.2 ⟨j, h⟩ y)

@[simp]
theorem fullCalibPsi_self (n : ℕ) {m : ℕ} {𝒴 : Type*} (i : Fin m) (u : ℝ)
    (w : FullCalibCondSpace n 𝒴 i) (y : 𝒴) : fullCalibPsi n i u w i y = u := by
  simp [fullCalibPsi]

@[simp]
theorem fullCalibPsi_of_ne (n : ℕ) {m : ℕ} {𝒴 : Type*} (i : Fin m) (u : ℝ)
    (w : FullCalibCondSpace n 𝒴 i) {j : Fin m} (hj : j ≠ i) (y : 𝒴) :
    fullCalibPsi n i u w j y = conformalRankTerm w.1 u (w.2 ⟨j, hj⟩ y) := by
  simp [fullCalibPsi, hj]

/-- Explicit formula for `fullCalibPsi` at `j ≠ i` when `w.1` is antitone. -/
theorem fullCalibPsi_of_ne_of_antitone (n : ℕ) {m : ℕ} {𝒴 : Type*} (i : Fin m) (u : ℝ)
    {w : FullCalibCondSpace n 𝒴 i} (hw : Antitone w.1) {j : Fin m} (hj : j ≠ i) (y : 𝒴) :
    fullCalibPsi n i u w j y =
      (((if w.1 (descRankIdx n u) < w.2 ⟨j, hj⟩ y then 1 else 0) +
        #(@Finset.filter (Fin (n + 1)) (fun k ↦ w.2 ⟨j, hj⟩ y ≤ w.1 k) (Classical.decPred _)
          Finset.univ) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical simp only [fullCalibPsi, hj, ↓reduceDIte, conformalRankTerm, sortedDesc_of_antitone hw]

/-- `fullCalibPsi` is monotone in `u` on `[0, 1]` for every `i`, `w`, `j`, and `y`. -/
theorem fullCalibPsi_mono (n : ℕ) {m : ℕ} {𝒴 : Type*} (i : Fin m)
    (w : FullCalibCondSpace n 𝒴 i) (j : Fin m) (y : 𝒴) :
    MonotoneOn (fun u ↦ fullCalibPsi n i u w j y) (Set.Icc (0 : ℝ) 1) := fun _ _ _ _ hu ↦ by
  simp only [fullCalibPsi]; split_ifs with hj <;> [exact hu;
    exact conformalRankTerm_mono w.1 (w.2 ⟨j, hj⟩ y) hu]

/-- `fullCalibPsi` takes values in `[0, 1]` whenever `u ∈ [0, 1]`. -/
theorem fullCalibPsi_mem_Icc (n : ℕ) {m : ℕ} {𝒴 : Type*} (i : Fin m) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (w : FullCalibCondSpace n 𝒴 i) (j : Fin m) (y : 𝒴) :
    fullCalibPsi n i u w j y ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [fullCalibPsi]; split_ifs with hj <;> [exact hu;
    exact conformalRankTerm_mem_Icc w.1 u (w.2 ⟨j, hj⟩ y)]

section FullCalibDefs

variable {n m : ℕ} {𝒳 𝒴 : Type*}
  (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)

/-- Full-calibrated conformal `p`-value at test point `i` and candidate label `y`. -/
noncomputable def fullCalibP (i : Fin m) (y : 𝒴) : ℝ :=
  fullCalibratedPValue (S X) (fun j : Fin n ↦ X (Fin.castAdd m j))
    (fun j : Fin n ↦ Y (Fin.castAdd m j)) (X (Fin.natAdd n i)) y

/-- Vector of the `n` calibration scores followed by the `i`-th true test score. -/
def fullCalibScores (i : Fin m) : Fin (n + 1) → ℝ :=
  fun k ↦ S X (Y (fullCalibEmb n m i k)) (X (fullCalibEmb n m i k))

/-- Conditioning variable `W_i` for full-calibrated conformal `p`-values. -/
noncomputable def fullCalibW (i : Fin m) : FullCalibCondSpace n 𝒴 i :=
  (sortedDesc (fullCalibScores S X Y i), fun j y ↦ S X y (X (Fin.natAdd n j.1)))

/-- Exact rank identity for the true-label full-calibrated `p`-value. -/
theorem fullCalibP_true_eq_descRank_div (i : Fin m) :
    fullCalibP S X Y i (Y (Fin.natAdd n i)) =
      (descRank (fullCalibScores S X Y i) (Fin.last n) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical
  rw [fullCalibP, fullCalibratedPValue_def]; simp only [Fintype.card_fin]; congr 1; norm_cast
  simpa [fullCalibScores, fullCalibEmb, finLastCasesEmb_last, finLastCasesEmb_castSucc] using
    one_add_card_ge_last_eq_descRank (fullCalibScores S X Y i)

/-- Pointwise reconstruction identity under injectivity of `fullCalibScores S X Y i`. -/
theorem fullCalibP_eq_fullCalibPsi_of_injective (i : Fin m)
    (hinj : Function.Injective (fullCalibScores S X Y i)) {j : Fin m} (hj : j ≠ i) (y : 𝒴) :
    fullCalibP S X Y j y =
      fullCalibPsi n i (fullCalibP S X Y i (Y (Fin.natAdd n i))) (fullCalibW S X Y i) j y := by
  classical
  simp only [fullCalibPsi, hj, ↓reduceDIte]
  rw [fullCalibP_true_eq_descRank_div]; dsimp only [fullCalibW]
  rw [conformalRankTerm_sortedDesc_eq hinj, fullCalibP, fullCalibratedPValue_def]
  simp only [Fintype.card_fin, fullCalibScores, fullCalibEmb, finLastCasesEmb_castSucc,
    Function.Embedding.refl_apply]

end FullCalibDefs

/-- Almost-sure reconstruction `fullCalibP S (X ω) (Y ω) j y = fullCalibPsi n i p_i W_i j y`. -/
theorem fullCalibP_ae_eq_fullCalibPsi {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → 𝒴) (i : Fin m)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (fullCalibScores S (X ω) (Y ω) i)) :
    ∀ᵐ ω ∂μ, ∀ (j : Fin m), j ≠ i → ∀ y : 𝒴,
      fullCalibP S (X ω) (Y ω) j y =
        fullCalibPsi n i (fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i)))
          (fullCalibW S (X ω) (Y ω) i) j y :=
  hinj.mono fun _ hω _ hj y ↦ fullCalibP_eq_fullCalibPsi_of_injective S _ _ i hω hj y

section FullCalibMeasAndProb

variable {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → 𝒴)
  (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
  (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
include hS_meas hXY_meas

private theorem fullCalib_perm_invariance {μ : Measure Ω} (hS_inv : IsPermInvariantScore S)
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ) (i : Fin m) :
    ∀ σ : Equiv.Perm (Fin (n + 1)),
      Measure.map (fun ω ↦ (fun k ↦ fullCalibScores S (X ω) (Y ω) i (σ k),
          fun (j : {j : Fin m // j ≠ i}) y ↦ S (X ω) y (X ω (Fin.natAdd n j.1)))) μ =
        Measure.map (fun ω ↦ (fullCalibScores S (X ω) (Y ω) i,
          fun (j : {j : Fin m // j ≠ i}) y ↦ S (X ω) y (X ω (Fin.natAdd n j.1)))) μ := fun σ ↦ by
  let e := fullCalibEmb n m i; let σ' : Equiv.Perm (Fin (n + m)) := σ.viaEmbedding e
  let F : (Fin (n + m) → 𝒳 × 𝒴) → FullCalibCondSpace n 𝒴 i := fun xy ↦
    (fullCalibScores S (fun l ↦ (xy l).1) (fun l ↦ (xy l).2) i,
      fun j y ↦ S (fun l ↦ (xy l).1) y (xy (Fin.natAdd n j.1)).1)
  have hF_meas : Measurable F := by
    have hX_p : Measurable (fun (xy : Fin (n + m) → 𝒳 × 𝒴) (l : Fin (n + m)) ↦ (xy l).1) :=
      Measurable.of_eval fun l ↦ measurable_fst.comp (measurable_pi_apply l)
    exact (Measurable.of_eval fun k ↦ hS_meas.comp (hX_p.prodMk
      ((measurable_snd.comp (measurable_pi_apply (e k))).prodMk
        (measurable_fst.comp (measurable_pi_apply (e k)))))).prodMk
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun y ↦ hS_meas.comp (hX_p.prodMk
        (measurable_const.prodMk (measurable_fst.comp (measurable_pi_apply (Fin.natAdd n j.1))))))
  have hcomp : (fun ω ↦ (fun k ↦ fullCalibScores S (X ω) (Y ω) i (σ k),
      (F fun l ↦ (X ω l, Y ω l)).2)) = F ∘ (fun ω l ↦ (X ω (σ' l), Y ω (σ' l))) := by
    funext ω; refine Prod.ext (funext fun k ↦ ?_) (funext fun j ↦ funext fun y ↦ ?_)
    · change S (X ω) (Y ω (e (σ k))) (X ω (e (σ k))) =
        S (fun l ↦ X ω (σ' l)) (Y ω (σ' (e k))) (X ω (σ' (e k)))
      rw [hS_inv (X ω) σ', Equiv.Perm.viaEmbedding_apply]
    · change S (X ω) y (X ω (Fin.natAdd n j.1)) =
        S (fun l ↦ X ω (σ' l)) y (X ω (σ' (Fin.natAdd n j.1)))
      rw [hS_inv (X ω) σ', Equiv.Perm.viaEmbedding_apply_of_notMem
        (hx := show Fin.natAdd n j.1 ∉ Set.range e from natAdd_notMem_range_finLastCasesEmb _ j.2)]
  change Measure.map (fun ω ↦ (fun k ↦ fullCalibScores S (X ω) (Y ω) i (σ k),
      (F fun l ↦ (X ω l, Y ω l)).2)) μ = Measure.map (F ∘ fun ω l ↦ (X ω l, Y ω l)) μ
  rw [hcomp, ← Measure.map_map hF_meas (measurable_comp_perm hXY_meas σ'),
    ← Measure.map_map hF_meas hXY_meas, h_exch σ']

private theorem measurable_fullCalibScores (i : Fin m) :
    Measurable fun ω ↦ fullCalibScores S (X ω) (Y ω) i := by
  have hX : Measurable X :=
    Measurable.of_eval fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp hXY_meas)
  exact Measurable.of_eval fun k ↦ hS_meas.comp (hX.prodMk
    ((measurable_snd.comp ((measurable_pi_apply (fullCalibEmb n m i k)).comp hXY_meas)).prodMk
      ((measurable_pi_apply (fullCalibEmb n m i k)).comp hX)))

private theorem measurable_fullCalibAux (i : Fin m) :
    Measurable fun ω (j : {j : Fin m // j ≠ i}) (y : 𝒴) ↦ S (X ω) y (X ω (Fin.natAdd n j.1)) := by
  have hX : Measurable X :=
    Measurable.of_eval fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp hXY_meas)
  exact Measurable.of_eval fun j ↦ Measurable.of_eval fun y ↦ hS_meas.comp (hX.prodMk
    (measurable_const.prodMk ((measurable_pi_apply (Fin.natAdd n j.1)).comp hX)))

/-- Measurability of `ω ↦ fullCalibW S (X ω) (Y ω) i`. -/
theorem measurable_fullCalibW (i : Fin m) : Measurable fun ω ↦ fullCalibW S (X ω) (Y ω) i :=
  (measurable_sortedDesc.comp (measurable_fullCalibScores S X Y hS_meas hXY_meas i)).prodMk
    (measurable_fullCalibAux S X Y hS_meas hXY_meas i)

/-- Measurability of `ω ↦ fullCalibP S (X ω) (Y ω) j y`. -/
theorem measurable_fullCalibP (j : Fin m) (y : 𝒴) :
    Measurable fun ω ↦ fullCalibP S (X ω) (Y ω) j y := by
  classical
  have hX : Measurable X :=
    Measurable.of_eval fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp hXY_meas)
  rw [show (fun ω ↦ fullCalibP S (X ω) (Y ω) j y) =
      fun ω ↦ ((1 + ∑ l : Fin n, (if S (X ω) y (X ω (Fin.natAdd n j)) ≤
          S (X ω) (Y ω (Fin.castAdd m l)) (X ω (Fin.castAdd m l)) then (1 : ℕ) else 0) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) by
    ext ω; rw [fullCalibP, fullCalibratedPValue_def, Finset.card_filter]; simp]
  have htest : Measurable fun ω ↦ S (X ω) y (X ω (Fin.natAdd n j)) :=
    hS_meas.comp (hX.prodMk (measurable_const.prodMk
      ((measurable_pi_apply (Fin.natAdd n j)).comp hX)))
  exact ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp (measurable_const.add
    (Finset.measurable_fun_sum _ fun l _ ↦ Measurable.ite (measurableSet_le htest
      (hS_meas.comp (hX.prodMk ((measurable_snd.comp ((measurable_pi_apply
        (Fin.castAdd m l)).comp hXY_meas)).prodMk ((measurable_pi_apply (Fin.castAdd m l)).comp
        hX))))) measurable_const measurable_const))).div_const _

/-- Measurability of the true-label full-calibrated `p`-value at test index `i`. -/
theorem measurable_fullCalibP_true (i : Fin m) :
    Measurable fun ω ↦ fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i)) := by
  rw [show (fun ω ↦ fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i))) =
      fun ω ↦ (descRank (fullCalibScores S (X ω) (Y ω) i) (Fin.last n) : ℝ) / ((n + 1 : ℕ) : ℝ)
    from funext fun ω ↦ fullCalibP_true_eq_descRank_div S (X ω) (Y ω) i]
  exact (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) / ((n + 1 : ℕ) : ℝ))).comp
    ((measurable_descRank (Fin.last n)).comp (measurable_fullCalibScores S X Y hS_meas hXY_meas i))

section FullCalibLaws

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hS_inv : IsPermInvariantScore S)
  (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
  (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
include hS_inv h_exch hinj

/-- Independence of `fullCalibP ... i (Y (n + i))` and `fullCalibW ... i`. -/
theorem indepFun_fullCalibP_fullCalibW (i : Fin m) :
    IndepFun (fun ω ↦ fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i)))
      (fun ω ↦ fullCalibW S (X ω) (Y ω) i) μ := by
  rw [show (fun ω ↦ fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i))) =
      fun ω ↦ (descRank (fullCalibScores S (X ω) (Y ω) i) (Fin.last n) : ℝ) / ((n + 1 : ℕ) : ℝ)
    from funext fun ω ↦ fullCalibP_true_eq_descRank_div S (X ω) (Y ω) i]
  exact exchangeable_descRank_div_indepFun (measurable_fullCalibScores S X Y hS_meas hXY_meas i)
    (measurable_fullCalibAux S X Y hS_meas hXY_meas i)
    (fullCalib_perm_invariance S X Y hS_meas hXY_meas hS_inv h_exch i)
    (hinj.mono fun _ hω ↦ hω.comp (fullCalibEmb n m i).injective) (Fin.last n)

/-- Exact floor CDF of the true-label full-calibrated `p`-value on `[0, 1]`. -/
theorem fullCalibP_cdf (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i)) ≤ t} =
      (Nat.floor (t * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  simp_rw [fullCalibP_true_eq_descRank_div]
  exact exchangeable_descRank_div_cdf (measurable_fullCalibScores S X Y hS_meas hXY_meas i)
    (measurable_fullCalibAux S X Y hS_meas hXY_meas i)
    (fullCalib_perm_invariance S X Y hS_meas hXY_meas hS_inv h_exch i)
    (hinj.mono fun _ hω ↦ hω.comp (fullCalibEmb n m i).injective) (Fin.last n) ht

/-- Super-uniformity of the true-label full-calibrated `p`-value on `[0, 1]`. -/
theorem fullCalibP_superUniform (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i)) ≤ t} ≤ t := by
  rw [fullCalibP_cdf S X Y hS_meas hXY_meas hS_inv h_exch hinj i ht]
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg ht.1 (by positivity)))

end FullCalibLaws
end FullCalibMeasAndProb
end FullCalibratedDependence

/-! ### 4. Class-calibrated conformal p-values (class-conditional model) -/

section ClassCalibratedDependence

/-- Class-preserving exchangeability for deterministic labels `Y : κ → 𝒴`. -/
def IsClassExchangeable {κ 𝒳 𝒴 Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (Y : κ → 𝒴) (X : Ω → κ → 𝒳) (μ : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm κ, (∀ k : κ, Y (σ k) = Y k) →
    Measure.map (fun ω k ↦ X ω (σ k)) μ = Measure.map X μ

@[simp, grind =]
theorem isClassExchangeable_iff {κ 𝒳 𝒴 Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (Y : κ → 𝒴) (X : Ω → κ → 𝒳) (μ : Measure Ω) :
    IsClassExchangeable Y X μ ↔
      ∀ σ : Equiv.Perm κ, (∀ k : κ, Y (σ k) = Y k) →
        Measure.map (fun ω k ↦ X ω (σ k)) μ = Measure.map X μ := Iff.rfl

/-- Mutually independent covariates identically distributed within each label class satisfy
`IsClassExchangeable`. -/
theorem isClassExchangeable_of_iIndepFun {κ 𝒳 𝒴 Ω : Type*} [Finite κ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : κ → 𝒴) {X : Ω → κ → 𝒳} (h_indep : iIndepFun (fun k ω ↦ X ω k) μ)
    (h_meas : ∀ k, AEMeasurable (fun ω ↦ X ω k) μ)
    (h_ident : ∀ k l : κ, Y k = Y l → IdentDistrib (fun ω ↦ X ω k) (fun ω ↦ X ω l) μ μ) :
    IsClassExchangeable Y X μ := by
  cases nonempty_fintype κ; intro σ hσ
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦ h_meas (σ k)).mp (h_indep.precomp σ.injective),
    (iIndepFun_iff_map_fun_eq_pi_map h_meas).mp h_indep]
  congr 1; funext k; exact (h_ident (σ k) k (hσ k)).map_eq

/-- Calibration indices sharing the true label `Y (Fin.natAdd n i)` of test point `i`. -/
noncomputable def classCalibSet {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun j : Fin n ↦ Y (Fin.castAdd m j) = Y (Fin.natAdd n i)

/-- Number of calibration examples sharing label `Y (Fin.natAdd n i)`. -/
noncomputable def classCalibCard {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) : ℕ :=
  #(classCalibSet Y i)

/-- Embedding of the same-class calibration indices together with test index `i`. -/
noncomputable def classCalibEmb {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) :
    Fin (classCalibCard Y i + 1) ↪ Fin (n + m) :=
  finLastCasesEmb i ⟨fun l ↦ ((classCalibSet Y i).equivFin.symm l).1,
    fun _ _ h ↦ (classCalibSet Y i).equivFin.symm.injective (Subtype.ext h)⟩

private theorem classCalibEmb_label {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m)
    (k : Fin (classCalibCard Y i + 1)) : Y (classCalibEmb Y i k) = Y (Fin.natAdd n i) := by
  classical
  induction k using Fin.lastCases with
  | last => rw [classCalibEmb, finLastCasesEmb_last]
  | cast l =>
    rw [classCalibEmb, finLastCasesEmb_castSucc]
    have hmem : ((classCalibSet Y i).equivFin.symm l).1 ∈ classCalibSet Y i :=
      ((classCalibSet Y i).equivFin.symm l).2
    change Y (Fin.castAdd m ((classCalibSet Y i).equivFin.symm l).1) = Y (Fin.natAdd n i)
    generalize ((classCalibSet Y i).equivFin.symm l).1 = j at hmem ⊢
    unfold classCalibSet at hmem; exact (Finset.mem_filter.mp hmem).2

/-- Conditioning space type for class-calibrated conformal `p`-values. -/
abbrev ClassCalibCondSpace {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) : Type _ :=
  (Fin (classCalibCard Y i + 1) → ℝ) × ({j : Fin m // j ≠ i} → ℝ) ×
    ({j : Fin m // j ≠ i} → {y : 𝒴 // y ≠ Y (Fin.natAdd n i)} → ℝ)

/-- Monotone reconstruction map `Ψ_i(u, w)` for class-calibrated `p`-values. -/
noncomputable def classCalibPsi {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m)
    (u : ℝ) (w : ClassCalibCondSpace Y i) (j : Fin m) (y : 𝒴) : ℝ := by
  classical
  exact if hj : j = i then u
    else if hy : y = Y (Fin.natAdd n i) then conformalRankTerm w.1 u (w.2.1 ⟨j, hj⟩)
    else w.2.2 ⟨j, hj⟩ ⟨y, hy⟩

@[simp]
theorem classCalibPsi_self {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) (u : ℝ)
    (w : ClassCalibCondSpace Y i) (y : 𝒴) : classCalibPsi Y i u w i y = u := by
  classical simp [classCalibPsi]

@[simp]
theorem classCalibPsi_of_ne_same {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) (u : ℝ)
    (w : ClassCalibCondSpace Y i) {j : Fin m} (hj : j ≠ i) :
    classCalibPsi Y i u w j (Y (Fin.natAdd n i)) = conformalRankTerm w.1 u (w.2.1 ⟨j, hj⟩) := by
  classical simp [classCalibPsi, hj]

@[simp]
theorem classCalibPsi_of_ne_ne {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m) (u : ℝ)
    (w : ClassCalibCondSpace Y i) {j : Fin m} (hj : j ≠ i) {y : 𝒴}
    (hy : y ≠ Y (Fin.natAdd n i)) :
    classCalibPsi Y i u w j y = w.2.2 ⟨j, hj⟩ ⟨y, hy⟩ := by
  classical simp [classCalibPsi, hj, hy]

/-- `classCalibPsi` is monotone in `u` on `[0, 1]` for every `Y`, `i`, `w`, `j`, and `y`. -/
theorem classCalibPsi_mono {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m)
    (w : ClassCalibCondSpace Y i) (j : Fin m) (y : 𝒴) :
    MonotoneOn (fun u ↦ classCalibPsi Y i u w j y) (Set.Icc (0 : ℝ) 1) := fun _ _ _ _ hu ↦ by
  classical simp only [classCalibPsi]
  split_ifs with hj hy <;> [exact hu; exact conformalRankTerm_mono w.1 (w.2.1 ⟨j, hj⟩) hu;
    exact le_rfl]

/-- `classCalibPsi` takes values in `[0, 1]` whenever `u ∈ [0, 1]` and off-class entries lie in
`[0, 1]`. -/
theorem classCalibPsi_mem_Icc {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ClassCalibCondSpace Y i}
    (hw : ∀ j' y', w.2.2 j' y' ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) (y : 𝒴) :
    classCalibPsi Y i u w j y ∈ Set.Icc (0 : ℝ) 1 := by
  classical simp only [classCalibPsi]
  split_ifs with hj hy <;> [exact hu; exact conformalRankTerm_mem_Icc w.1 u (w.2.1 ⟨j, hj⟩);
    exact hw ⟨j, hj⟩ ⟨y, hy⟩]

section ClassCalibDefs

variable {n m : ℕ} {𝒳 𝒴 : Type*}
  (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)

/-- Class-calibrated conformal `p`-value at test point `i` and candidate label `y`. -/
noncomputable def classCalibP (i : Fin m) (y : 𝒴) : ℝ :=
  classCalibratedPValue (S X) (fun j : Fin n ↦ X (Fin.castAdd m j))
    (fun j : Fin n ↦ Y (Fin.castAdd m j)) (X (Fin.natAdd n i)) y

/-- Vector of same-class calibration scores followed by the `i`-th true test score. -/
noncomputable def classCalibScores (i : Fin m) : Fin (classCalibCard Y i + 1) → ℝ :=
  fun k ↦ S X (Y (Fin.natAdd n i)) (X (classCalibEmb Y i k))

/-- Conditioning variable `W_i` for class-calibrated conformal `p`-values. -/
noncomputable def classCalibW (i : Fin m) : ClassCalibCondSpace Y i :=
  (sortedDesc (classCalibScores S X Y i),
    (fun j ↦ S X (Y (Fin.natAdd n i)) (X (Fin.natAdd n j.1))),
    (fun j y ↦ classCalibP S X Y j.1 y.1))

/-- `classCalibPsi` evaluated at `classCalibW S X Y i` takes values in `[0, 1]` for `u ∈ [0, 1]`.
-/
theorem classCalibPsi_classCalibW_mem_Icc (i : Fin m) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin m) (y : 𝒴) :
    classCalibPsi Y i u (classCalibW S X Y i) j y ∈ Set.Icc (0 : ℝ) 1 :=
  classCalibPsi_mem_Icc Y i hu (fun _ _ ↦ classCalibratedPValue_mem_Icc _ _ _ _ _) j y

private theorem classCalibP_same_class_eq (i j : Fin m) :
    classCalibP S X Y j (Y (Fin.natAdd n i)) =
      ((1 + #(@Finset.filter (Fin (classCalibCard Y i))
        (fun l ↦ S X (Y (Fin.natAdd n i)) (X (Fin.natAdd n j)) ≤
          classCalibScores S X Y i (Fin.castSucc l))
        (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ) := by
  classical
  rw [classCalibP, classCalibratedPValue_def]; dsimp only
  have hD : @Finset.filter (Fin n) (fun l ↦ Y (Fin.castAdd m l) = Y (Fin.natAdd n i))
      (Classical.decPred _) Finset.univ = classCalibSet Y i := by unfold classCalibSet; congr! 1
  rw [hD]; congr 2; congr 1
  let eFin : {j : Fin n // j ∈ classCalibSet Y i} ≃ Fin (classCalibCard Y i) :=
    (classCalibSet Y i).equivFin
  have hcast : ∀ k : Fin (classCalibCard Y i),
      classCalibEmb Y i (Fin.castSucc k) = Fin.castAdd m (eFin.symm k).1 := fun k ↦ by
    rw [classCalibEmb, finLastCasesEmb_castSucc]; rfl
  refine Finset.card_bij (fun l hl ↦ eFin ⟨l, (Finset.mem_filter.mp hl).1⟩) (fun l hl ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (eFin.injective h)) (fun l hl ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [classCalibScores, hcast, Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hl).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, classCalibScores, hcast] at hl
    exact ⟨(eFin.symm l).1, Finset.mem_filter.mpr ⟨(eFin.symm l).2, hl⟩, eFin.apply_symm_apply l⟩

/-- Exact rank identity for the true-label class-calibrated `p`-value. -/
theorem classCalibP_true_eq_descRank_div (i : Fin m) :
    classCalibP S X Y i (Y (Fin.natAdd n i)) =
      (descRank (classCalibScores S X Y i) (Fin.last (classCalibCard Y i)) : ℝ) /
        ((classCalibCard Y i + 1 : ℕ) : ℝ) := by
  classical
  rw [classCalibP_same_class_eq]; congr 1; norm_cast
  have hlast : S X (Y (Fin.natAdd n i)) (X (Fin.natAdd n i)) =
      classCalibScores S X Y i (Fin.last (classCalibCard Y i)) := by
    rw [classCalibScores, classCalibEmb, finLastCasesEmb_last]
  rw [hlast]; exact one_add_card_ge_last_eq_descRank (classCalibScores S X Y i)

/-- Pointwise reconstruction identity for `classCalibP` under injectivity of
`classCalibScores S X Y i`. -/
theorem classCalibP_eq_classCalibPsi_of_injective (i : Fin m)
    (hinj : Function.Injective (classCalibScores S X Y i)) {j : Fin m} (hj : j ≠ i) (y : 𝒴) :
    classCalibP S X Y j y =
      classCalibPsi Y i (classCalibP S X Y i (Y (Fin.natAdd n i))) (classCalibW S X Y i) j y := by
  classical
  simp only [classCalibPsi, hj, ↓reduceDIte]; split_ifs with hy
  · subst hy; rw [classCalibP_true_eq_descRank_div]; dsimp only [classCalibW]
    rw [conformalRankTerm_sortedDesc_eq hinj, classCalibP_same_class_eq]
  · rfl

end ClassCalibDefs

/-- Almost-sure reconstruction `classCalibP S (X ω) Y j y = classCalibPsi Y i p_i W_i j y`. -/
theorem classCalibP_ae_eq_classCalibPsi {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (X : Ω → Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴) (i : Fin m)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (classCalibScores S (X ω) Y i)) :
    ∀ᵐ ω ∂μ, ∀ (j : Fin m), j ≠ i → ∀ y : 𝒴,
      classCalibP S (X ω) Y j y =
        classCalibPsi Y i (classCalibP S (X ω) Y i (Y (Fin.natAdd n i)))
          (classCalibW S (X ω) Y i) j y :=
  hinj.mono fun _ hω _ hj y ↦ classCalibP_eq_classCalibPsi_of_injective S _ Y i hω hj y

/-- Almost-sure injectivity of `classCalibScores` restricted from global score injectivity. -/
theorem classCalibScores_injective_of_all {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (X : Ω → Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (i : Fin m) : ∀ᵐ ω ∂μ, Function.Injective (classCalibScores S (X ω) Y i) :=
  hinj.mono fun _ hω _ _ heq ↦ (classCalibEmb Y i).injective
    (hω (by simpa only [classCalibScores, classCalibEmb_label] using heq))

section ClassCalibMeasAndProb

variable {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Ω → Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
  (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
  (hX_meas : Measurable X)
include hS_meas hX_meas

/-- Measurability of `ω ↦ classCalibP S (X ω) Y j y`. -/
theorem measurable_classCalibP (j : Fin m) (y : 𝒴) :
    Measurable fun ω ↦ classCalibP S (X ω) Y j y := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter fun l : Fin n ↦ Y (Fin.castAdd m l) = y
  rw [show (fun ω ↦ classCalibP S (X ω) Y j y) =
      fun ω ↦ ((1 + ∑ l ∈ D, (if S (X ω) y (X ω (Fin.natAdd n j)) ≤
          S (X ω) y (X ω (Fin.castAdd m l)) then (1 : ℕ) else 0) : ℕ) : ℝ) / ((#D + 1 : ℕ) : ℝ) by
    ext ω; rw [classCalibP, classCalibratedPValue_def]; dsimp only; rw [Finset.card_filter]]
  have htest : Measurable fun ω ↦ S (X ω) y (X ω (Fin.natAdd n j)) :=
    (hS_meas y).comp (hX_meas.prodMk ((measurable_pi_apply (Fin.natAdd n j)).comp hX_meas))
  exact ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp (measurable_const.add
    (Finset.measurable_fun_sum _ fun l _ ↦ Measurable.ite (measurableSet_le htest ((hS_meas y).comp
      (hX_meas.prodMk ((measurable_pi_apply (Fin.castAdd m l)).comp hX_meas))))
      measurable_const measurable_const))).div_const _

private theorem measurable_classCalibScores (i : Fin m) :
    Measurable fun ω ↦ classCalibScores S (X ω) Y i :=
  Measurable.of_eval fun k ↦ (hS_meas (Y (Fin.natAdd n i))).comp
    (hX_meas.prodMk ((measurable_pi_apply (classCalibEmb Y i k)).comp hX_meas))

private theorem measurable_classCalibAux (i : Fin m) :
    Measurable fun ω ↦
      ((fun (j : {j : Fin m // j ≠ i}) ↦ S (X ω) (Y (Fin.natAdd n i)) (X ω (Fin.natAdd n j.1))),
       (fun (j : {j : Fin m // j ≠ i}) (y : {y : 𝒴 // y ≠ Y (Fin.natAdd n i)}) ↦
          classCalibP S (X ω) Y j.1 y.1)) := by
  have h1 : Measurable fun ω (j : {j : Fin m // j ≠ i}) ↦
      S (X ω) (Y (Fin.natAdd n i)) (X ω (Fin.natAdd n j.1)) :=
    Measurable.of_eval fun j ↦ (hS_meas (Y (Fin.natAdd n i))).comp
      (hX_meas.prodMk ((measurable_pi_apply (Fin.natAdd n j.1)).comp hX_meas))
  have h2 : Measurable fun ω (j : {j : Fin m // j ≠ i}) (y : {y : 𝒴 // y ≠ Y (Fin.natAdd n i)}) ↦
      classCalibP S (X ω) Y j.1 y.1 :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun y ↦
      measurable_classCalibP S X Y hS_meas hX_meas j.1 y.1
  exact h1.prodMk h2

/-- Measurability of `ω ↦ classCalibW S (X ω) Y i`. -/
theorem measurable_classCalibW (i : Fin m) : Measurable fun ω ↦ classCalibW S (X ω) Y i :=
  (measurable_sortedDesc.comp (measurable_classCalibScores S X Y hS_meas hX_meas i)).prodMk
    (measurable_classCalibAux S X Y hS_meas hX_meas i)

private theorem classCalib_perm_invariance {μ : Measure Ω} (hS_inv : IsPermInvariantScore S)
    (h_exch : IsClassExchangeable Y X μ) (i : Fin m) :
    ∀ σ : Equiv.Perm (Fin (classCalibCard Y i + 1)),
      Measure.map (fun ω ↦ (fun k ↦ classCalibScores S (X ω) Y i (σ k),
          ((fun (j : {j : Fin m // j ≠ i}) ↦
              S (X ω) (Y (Fin.natAdd n i)) (X ω (Fin.natAdd n j.1))),
           (fun (j : {j : Fin m // j ≠ i}) (y : {y : 𝒴 // y ≠ Y (Fin.natAdd n i)}) ↦
              classCalibP S (X ω) Y j.1 y.1)))) μ =
        Measure.map (fun ω ↦ (classCalibScores S (X ω) Y i,
          ((fun (j : {j : Fin m // j ≠ i}) ↦
              S (X ω) (Y (Fin.natAdd n i)) (X ω (Fin.natAdd n j.1))),
           (fun (j : {j : Fin m // j ≠ i}) (y : {y : 𝒴 // y ≠ Y (Fin.natAdd n i)}) ↦
              classCalibP S (X ω) Y j.1 y.1)))) μ := fun σ ↦ by
  classical
  let e := classCalibEmb Y i; let σ' : Equiv.Perm (Fin (n + m)) := σ.viaEmbedding e
  have hσ'_label : ∀ k : Fin (n + m), Y (σ' k) = Y k := fun k ↦ by
    by_cases hk : k ∈ Set.range e
    · rcases hk with ⟨r, rfl⟩; dsimp only [σ']
      rw [Equiv.Perm.viaEmbedding_apply, classCalibEmb_label Y i (σ r), classCalibEmb_label Y i r]
    · dsimp only [σ']; rw [Equiv.Perm.viaEmbedding_apply_of_notMem (hx := hk)]
  have h_notMem_test : ∀ (j : Fin m), j ≠ i → Fin.natAdd n j ∉ Set.range e :=
    fun _ hj ↦ natAdd_notMem_range_finLastCasesEmb _ hj
  have h_notMem_diff : ∀ k : Fin (n + m), Y k ≠ Y (Fin.natAdd n i) → k ∉ Set.range e :=
    fun _ hk ⟨r, hr⟩ ↦ hk (hr ▸ classCalibEmb_label Y i r)
  let F : (Fin (n + m) → 𝒳) → ClassCalibCondSpace Y i := fun x ↦
    (classCalibScores S x Y i,
      ((fun j ↦ S x (Y (Fin.natAdd n i)) (x (Fin.natAdd n j.1))),
       (fun j y ↦ classCalibP S x Y j.1 y.1)))
  have hF_meas : Measurable F :=
    (measurable_classCalibScores S id Y hS_meas measurable_id i).prodMk
      (measurable_classCalibAux S id Y hS_meas measurable_id i)
  have hcomp_lhs : (fun ω ↦ (fun k ↦ classCalibScores S (X ω) Y i (σ k), (F (X ω)).2)) =
      F ∘ (fun ω l ↦ X ω (σ' l)) := by
    funext ω; refine Prod.ext (funext fun k ↦ ?_)
      (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun y ↦ ?_))
    · change S (X ω) (Y (Fin.natAdd n i)) (X ω (e (σ k))) =
        S (fun l ↦ X ω (σ' l)) (Y (Fin.natAdd n i)) (X ω (σ' (e k)))
      rw [hS_inv (X ω) σ', Equiv.Perm.viaEmbedding_apply]
    · change S (X ω) (Y (Fin.natAdd n i)) (X ω (Fin.natAdd n j.1)) =
        S (fun l ↦ X ω (σ' l)) (Y (Fin.natAdd n i)) (X ω (σ' (Fin.natAdd n j.1)))
      rw [hS_inv (X ω) σ', Equiv.Perm.viaEmbedding_apply_of_notMem (hx := h_notMem_test j.1 j.2)]
    · change classCalibP S (X ω) Y j.1 y.1 = classCalibP S (fun l ↦ X ω (σ' l)) Y j.1 y.1
      rw [classCalibP, classCalibP, classCalibratedPValue_def, classCalibratedPValue_def]
      dsimp only; congr 2; congr 1; refine congrArg Finset.card (Finset.filter_congr fun l hl ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [hS_inv (X ω) σ', hS_inv (X ω) σ',
        Equiv.Perm.viaEmbedding_apply_of_notMem (hx := h_notMem_test j.1 j.2),
        Equiv.Perm.viaEmbedding_apply_of_notMem (hx := h_notMem_diff _ (hl ▸ y.2))]
  change Measure.map (fun ω ↦ (fun k ↦ classCalibScores S (X ω) Y i (σ k), (F (X ω)).2)) μ =
    Measure.map (F ∘ X) μ
  rw [hcomp_lhs, ← Measure.map_map hF_meas (measurable_comp_perm hX_meas σ'),
    ← Measure.map_map hF_meas hX_meas, h_exch σ' hσ'_label]

section ClassCalibLaws

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hS_inv : IsPermInvariantScore S)
  (h_exch : IsClassExchangeable Y X μ)
  (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
include hS_inv h_exch hinj

/-- Independence of `classCalibP ... i (Y (n + i))` and `classCalibW ... i`. -/
theorem indepFun_classCalibP_classCalibW (i : Fin m) :
    IndepFun (fun ω ↦ classCalibP S (X ω) Y i (Y (Fin.natAdd n i)))
      (fun ω ↦ classCalibW S (X ω) Y i) μ := by
  rw [show (fun ω ↦ classCalibP S (X ω) Y i (Y (Fin.natAdd n i))) =
      fun ω ↦ (descRank (classCalibScores S (X ω) Y i) (Fin.last (classCalibCard Y i)) : ℝ) /
        ((classCalibCard Y i + 1 : ℕ) : ℝ)
    from funext fun ω ↦ classCalibP_true_eq_descRank_div S (X ω) Y i]
  exact exchangeable_descRank_div_indepFun (measurable_classCalibScores S X Y hS_meas hX_meas i)
    (measurable_classCalibAux S X Y hS_meas hX_meas i)
    (classCalib_perm_invariance S X Y hS_meas hX_meas hS_inv h_exch i)
    (classCalibScores_injective_of_all S X Y hinj i) (Fin.last (classCalibCard Y i))

/-- Exact floor CDF of the true-label class-calibrated `p`-value on `[0, 1]`. -/
theorem classCalibP_cdf (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | classCalibP S (X ω) Y i (Y (Fin.natAdd n i)) ≤ t} =
      (Nat.floor (t * ((classCalibCard Y i + 1 : ℕ) : ℝ)) : ℝ) /
        ((classCalibCard Y i + 1 : ℕ) : ℝ) := by
  simp_rw [classCalibP_true_eq_descRank_div]
  exact exchangeable_descRank_div_cdf (measurable_classCalibScores S X Y hS_meas hX_meas i)
    (measurable_classCalibAux S X Y hS_meas hX_meas i)
    (classCalib_perm_invariance S X Y hS_meas hX_meas hS_inv h_exch i)
    (classCalibScores_injective_of_all S X Y hinj i) (Fin.last (classCalibCard Y i)) ht

/-- Super-uniformity of the true-label class-calibrated `p`-value on `[0, 1]`. -/
theorem classCalibP_superUniform (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | classCalibP S (X ω) Y i (Y (Fin.natAdd n i)) ≤ t} ≤ t := by
  rw [classCalibP_cdf S X Y hS_meas hX_meas hS_inv h_exch hinj i ht]
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg ht.1 (by positivity)))

end ClassCalibLaws
end ClassCalibMeasAndProb
end ClassCalibratedDependence

/-! ### 5. Factorization and finite-label measurability helpers -/

section MeasurabilityHelpers

/-- Joint measurability via finite factorization through `descRankIdx N : ℝ → Fin (N + 1)`. -/
theorem measurable_comp_descRankIdx {𝒲 β : Type*} [MeasurableSpace 𝒲] [MeasurableSpace β]
    (N : ℕ) {f : Fin (N + 1) → 𝒲 → β} (hf : ∀ k : Fin (N + 1), Measurable (f k)) :
    Measurable fun x : ℝ × 𝒲 ↦ f (descRankIdx N x.1) x.2 := fun B hB ↦ by
  rw [show (fun x : ℝ × 𝒲 ↦ f (descRankIdx N x.1) x.2) ⁻¹' B =
      ⋃ k : Fin (N + 1), ({u : ℝ | descRankIdx N u = k} ×ˢ (f k ⁻¹' B)) by
    ext ⟨u, w⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨descRankIdx N u, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton k).preimage (measurable_descRankIdx N)).prod (hB.preimage (hf k))

/-- Automatic measurability of `w ↦ adjustedPValue ℐ (p w)` on any finite label space `𝒴`. -/
theorem measurable_adjustedPValue_of_finite {𝒲 𝒴 : Type*} [MeasurableSpace 𝒲] [Finite 𝒴]
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {p : 𝒲 → 𝒴 → ℝ}
    (hp : ∀ y : 𝒴, Measurable fun w ↦ p w y) : Measurable fun w ↦ adjustedPValue ℐ (p w) := by
  classical
  cases nonempty_fintype 𝒴
  have h_Ioc : ∀ t : ℝ, 0 < t → t < 1 →
      MeasurableSet {w : 𝒲 | adjustedPValue ℐ (p w) ≤ t} := fun t ht0 ht1 ↦ by
    rw [show {w : 𝒲 | adjustedPValue ℐ (p w) ≤ t} =
        ⋃ S : Finset 𝒴, if (S : Set 𝒴) ∈ ℐ then
          ⋂ y : 𝒴, (if y ∈ S then {w : 𝒲 | t < p w y} else {w : 𝒲 | p w y ≤ t}) else ∅ by
      ext w; simp only [Set.mem_ofPred_eq, adjustedPValue_le_iff ℐ (p w) hdown
        (isRightContInformativeAt_of_finite ℐ (p w)) ht0 ht1, Set.mem_iUnion]; constructor
      · intro hmem; refine ⟨conformalFinPredSet (p w) t, ?_⟩
        have hcoe : (conformalFinPredSet (p w) t : Set 𝒴) ∈ ℐ := by
          simpa [coe_conformalFinPredSet] using hmem
        simp only [hcoe, ↓reduceIte, Set.mem_iInter]; intro y; split_ifs with hy
        · exact (mem_conformalFinPredSet_iff (p w) t y).mp hy
        · exact not_lt.mp fun hlt ↦ hy ((mem_conformalFinPredSet_iff (p w) t y).mpr hlt)
      · rintro ⟨S, hS⟩; by_cases hSI : (S : Set 𝒴) ∈ ℐ
        · simp only [hSI, ↓reduceIte, Set.mem_iInter] at hS
          rw [show conformalPredSet (p w) t = (S : Set 𝒴) by
            ext y; simp only [mem_conformalPredSet_iff, Finset.mem_coe]
            have hy := hS y; split_ifs at hy with hmem
            · exact ⟨fun _ ↦ hmem, fun _ ↦ hy⟩
            · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hy), fun hm ↦ absurd hm hmem⟩]; exact hSI
        · simp [hSI] at hS]
    refine MeasurableSet.iUnion fun S ↦ ?_; split_ifs
    · refine MeasurableSet.iInter fun y ↦ ?_; split_ifs
      · exact measurableSet_lt measurable_const (hp y)
      · exact measurableSet_le (hp y) measurable_const
    · exact MeasurableSet.empty
  refine measurable_of_Iic fun t ↦ ?_; change MeasurableSet {w : 𝒲 | adjustedPValue ℐ (p w) ≤ t}
  by_cases ht_lt0 : t < 0
  · rw [show {w : 𝒲 | adjustedPValue ℐ (p w) ≤ t} = ∅ by
      ext w; simp [not_le.mpr (lt_of_lt_of_le ht_lt0 (adjustedPValue_nonneg ℐ (p w)))]]
    exact MeasurableSet.empty
  · by_cases ht_ge1 : 1 ≤ t
    · rw [show {w : 𝒲 | adjustedPValue ℐ (p w) ≤ t} = Set.univ by
        ext w; simp [(adjustedPValue_le_one ℐ (p w)).trans ht_ge1]]; exact MeasurableSet.univ
    · by_cases ht0 : t = 0
      · subst ht0
        rw [show {w : 𝒲 | adjustedPValue ℐ (p w) ≤ 0} =
            ⋂ k : ℕ, {w : 𝒲 | adjustedPValue ℐ (p w) ≤ 1 / ((k : ℝ) + 2)} by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          refine ⟨fun h0 k ↦ h0.trans (by positivity), fun hall ↦
            le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
          rw [zero_add]; obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
          have h1 : 1 < (k : ℝ) * ε := (inv_lt_iff_one_lt_mul₀ hε).mp hk
          exact (hall k).trans ((div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
            (by nlinarith))]
        exact MeasurableSet.iInter fun k ↦ h_Ioc _ (by positivity)
          ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      · exact h_Ioc t (lt_of_le_of_ne (not_lt.mp ht_lt0) (Ne.symm ht0)) (not_le.mp ht_ge1)

/-- Joint measurability of `(u, w) ↦ adjustedPValue ℐ (fullCalibPsi n i u w j)` for `j ≠ i`. -/
theorem measurable_adjustedPValue_fullCalibPsi {n m : ℕ} {𝒴 : Type*}
    (ℐ : Set (Set 𝒴)) (i : Fin m) {j : Fin m} (hj : j ≠ i)
    (hgrid : ∀ k : Fin (n + 1), Measurable fun w : FullCalibCondSpace n 𝒴 i ↦
      adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w j)) :
    Measurable fun x : ℝ × FullCalibCondSpace n 𝒴 i ↦
      adjustedPValue ℐ (fullCalibPsi n i x.1 x.2 j) := by
  rw [show (fun x : ℝ × FullCalibCondSpace n 𝒴 i ↦ adjustedPValue ℐ (fullCalibPsi n i x.1 x.2 j)) =
      fun x ↦ adjustedPValue ℐ (fullCalibPsi n i
        ((((descRankIdx n x.1).1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) x.2 j) by
    funext ⟨u, w⟩; congr 1; funext y; simp only [fullCalibPsi, hj, ↓reduceDIte]
    exact conformalRankTerm_eq_grid _ _ _]
  exact measurable_comp_descRankIdx n hgrid

/-- Joint measurability of `(u, w) ↦ adjustedPValue ℐ (classCalibPsi Y i u w j)` for `j ≠ i`. -/
theorem measurable_adjustedPValue_classCalibPsi {n m : ℕ} {𝒴 : Type*}
    (Y : Fin (n + m) → 𝒴) (ℐ : Set (Set 𝒴)) (i : Fin m) {j : Fin m} (hj : j ≠ i)
    (hgrid : ∀ k : Fin (classCalibCard Y i + 1), Measurable fun w : ClassCalibCondSpace Y i ↦
      adjustedPValue ℐ (classCalibPsi Y i
        (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)) w j)) :
    Measurable fun x : ℝ × ClassCalibCondSpace Y i ↦
      adjustedPValue ℐ (classCalibPsi Y i x.1 x.2 j) := by
  classical
  rw [show (fun x : ℝ × ClassCalibCondSpace Y i ↦ adjustedPValue ℐ (classCalibPsi Y i x.1 x.2 j)) =
      fun x ↦ adjustedPValue ℐ (classCalibPsi Y i
        ((((descRankIdx (classCalibCard Y i) x.1).1 + 1 : ℕ) : ℝ) /
          ((classCalibCard Y i + 1 : ℕ) : ℝ)) x.2 j) by
    funext ⟨u, w⟩; congr 1; funext y; simp only [classCalibPsi, hj, ↓reduceDIte]
    split_ifs <;> [exact conformalRankTerm_eq_grid _ _ _; rfl]]
  exact measurable_comp_descRankIdx (classCalibCard Y i) hgrid

end MeasurabilityHelpers

/-! ### 6. Non-vacuity witness -/

section Witness

/-- Concrete nontrivial finite-space model on `Fin 6 ≃ Equiv.Perm (Fin 3)` (`n = 1`, `m = 2`,
`𝒴 = Fin 2`, adaptive permutation-invariant score with distinct values) simultaneously satisfying
the hypotheses and conclusions of `exchangeable_descRank_indepFun_and_uniform` and
`fullCalibP_cdf`. -/
theorem conformal_dependence_nonvacuous :
    ∃ (ePerm : Fin 6 ≃ Equiv.Perm (Fin 3)),
      let μ : Measure (Fin 6) := ((6 : ℝ≥0∞)⁻¹) • Measure.count
      let X : Fin 6 → Fin (1 + 2) → Fin 3 := fun ω k ↦ ePerm ω k
      let Y : Fin 6 → Fin (1 + 2) → Fin 2 := fun ω k ↦ if ePerm ω k = 0 then 0 else 1
      let S : (Fin (1 + 2) → Fin 3) → Fin 2 → Fin 3 → ℝ :=
        fun X_all y x ↦ (x.1 : ℝ) + (if y = 0 then 0 else 10) + ∑ k : Fin 3, ((X_all k).1 : ℝ)
      Nontrivial (Fin 2) ∧ IsProbabilityMeasure μ ∧ IsPermInvariantScore S ∧
        IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ ∧
        (∀ ω : Fin 6, Function.Injective fun k : Fin (1 + 2) ↦ S (X ω) (Y ω k) (X ω k)) ∧
        IndepFun (fun ω ↦ descRank (fullCalibScores S (X ω) (Y ω) 0) (Fin.last 1))
          (fun ω ↦ (sortedDesc (fullCalibScores S (X ω) (Y ω) 0),
            fun (j : {j : Fin 2 // j ≠ 0}) y ↦ S (X ω) y (X ω (Fin.natAdd 1 j.1)))) μ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          μ.real {ω | fullCalibP S (X ω) (Y ω) 0 (Y ω (Fin.natAdd 1 0)) ≤ t} =
            (Nat.floor (t * ((1 + 1 : ℕ) : ℝ)) : ℝ) / ((1 + 1 : ℕ) : ℝ)) := by
  let ePerm : Fin 6 ≃ Equiv.Perm (Fin 3) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_perm, Nat.factorial])).symm
  refine ⟨ePerm, ?_⟩; intro μ X Y S
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hS_inv : IsPermInvariantScore S := fun X_all σ _ _ ↦ by
    simp only [S]; congr 1; exact Equiv.sum_comp σ fun k ↦ ((X_all k).1 : ℝ)
  have h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ := fun σ ↦ by
    let e : Fin 6 ≃ᵐ Fin 6 :=
      { toEquiv := (ePerm.trans (Equiv.mulRight σ)).trans ePerm.symm
        measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
    have he_map : Measure.map e μ = μ := by
      ext s _; rw [Measure.map_apply e.measurable MeasurableSet.of_discrete]
      simp only [μ, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.of_discrete,
        Set.encard_preimage_of_bijective e.bijective]
    rw [show (fun ω k ↦ (X ω (σ k), Y ω (σ k))) = (fun ω k ↦ (X ω k, Y ω k)) ∘ e by
      funext ω k; have hmul : ePerm (e ω) k = ePerm ω (σ k) := by
        simp only [e, MeasurableEquiv.coe_mk, Equiv.trans_apply, Equiv.apply_symm_apply,
          Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      simp [X, Y, hmul], ← Measure.map_map Measurable.of_discrete e.measurable, he_map]
  have hinj_all : ∀ ω : Fin 6, Function.Injective fun k : Fin (1 + 2) ↦ S (X ω) (Y ω k) (X ω k) :=
    fun ω k₁ k₂ heq ↦ by
      have hsub : ((ePerm ω k₁).1 : ℝ) + (if Y ω k₁ = 0 then (0 : ℝ) else 10) =
          ((ePerm ω k₂).1 : ℝ) + (if Y ω k₂ = 0 then (0 : ℝ) else 10) := by
        simp only [S, X] at heq; linarith
      have h1 : ((ePerm ω k₁).1 : ℝ) < 3 := Nat.cast_lt.mpr (ePerm ω k₁).2
      have h2 : ((ePerm ω k₂).1 : ℝ) < 3 := Nat.cast_lt.mpr (ePerm ω k₂).2
      have h10 : (0 : ℝ) ≤ (ePerm ω k₁).1 := Nat.cast_nonneg _
      have h20 : (0 : ℝ) ≤ (ePerm ω k₂).1 := Nat.cast_nonneg _
      exact (ePerm ω).injective (Fin.ext (by
        split_ifs at hsub <;>
          exact_mod_cast (by linarith : ((ePerm ω k₁).1 : ℝ) = ((ePerm ω k₂).1 : ℝ))))
  have hinj_ae := ae_of_all μ hinj_all
  exact ⟨inferInstance, hprob, hS_inv, h_exch, hinj_all,
    (exchangeable_descRank_indepFun_and_uniform
      (measurable_fullCalibScores S X Y Measurable.of_discrete Measurable.of_discrete 0)
      (measurable_fullCalibAux S X Y Measurable.of_discrete Measurable.of_discrete 0)
      (fullCalib_perm_invariance S X Y Measurable.of_discrete Measurable.of_discrete hS_inv h_exch
        0)
      (hinj_ae.mono fun _ hω ↦ hω.comp (fullCalibEmb 1 2 0).injective)).1,
    fun _ ht ↦ fullCalibP_cdf S X Y Measurable.of_discrete Measurable.of_discrete hS_inv h_exch
      hinj_ae 0 ht⟩
end Witness
end Papers.arxiv_2403_12295
