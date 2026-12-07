module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanmin Li, Yury Demidovich, Peter
   Richtárik, "Parallel AI Agent Collaboration as Graph-Structured Distributed Block
   Optimization", arXiv:2610.30074 (v1), https://arxiv.org/abs/2610.30074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30074.Defs
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.FractionalColoring.Duality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.WithBot

/-!
# Verified Proposal Integration

Formalization of singleton verification filtering (Section 2) and verified proposal integration
(Section 3, `sec:merge`) from Hanmin Li, Yury Demidovich, and Peter Richtárik,
*Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization*
(`arXiv:2610.30074v1`), using standard Lean axioms.

## Main declarations

- **Singleton verification filtering**: `filterProposal`, `filterProposals`, and nonnegativity of
  verified singleton gains (`singletonGain_filterProposal_nonneg`).
- **Exact additivity on independent sets**: `sub_applyProposals_eq_totalSingletonGain_of_indep`,
  `sub_applyProposals_restrictMatching_eq`, and `interactionSurplus_eq_zero_of_indep`.
- **Certified fractional merge rule**: `supportIndepSets`, `safeIndepSet`, `safeCandidate`,
  `totalSingletonGain_le_totalWeight_mul_maxScore`, `fractionalMerge_bound`, and
  `exists_optimal_fractionalMerge_bound`.
- **Ordinary-color and separable cases**: `integralColoring_merge_bound`, `bestColorClass`,
  `bestColorCandidate`, `ordinaryColor_bound`, and `separable_merge_eq`.
- **Optimistic integration and round procedure**: `fullUnionCandidate`, `optimisticCandidate`,
  `optimisticUnionGain`, `optimistic_gain_eq_max`, `optimistic_gain_eq_max_withBot`,
  `optimistic_gain_bound`, `optimisticRound`, and `optimisticRound_bound`.

## Source correspondence

- `main.tex`: Section 2 singleton filtering (`eq:gain`) and
  Section 3 (`sec:merge`, `eq:fractional-merge-rule`, `thm:fractional-merge`, `eq:fractional-add`,
  `cor:kappa`, `prop:optimistic`, `alg:round`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset

/-! ### 1. Singleton Verification Filtering -/

section Filtering

variable {I B : Type*} {X : B → Type*}

/-- Retain a proposed block replacement `y` if `raw = some y` and updating block `b` strictly
decreases `F` relative to the base artifact `x`; otherwise retain `x b`. -/
noncomputable def filterProposal [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (b : B) (raw : Option (X b)) : X b :=
  match raw with
  | some y =>
    let _ := Classical.dec (F (Function.update x b y) < F x)
    if F (Function.update x b y) < F x then y else x b
  | none => x b

theorem filterProposal_def [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (b : B) (raw : Option (X b)) :
    filterProposal F x b raw =
      match raw with
      | some y =>
        let _ := Classical.dec (F (Function.update x b y) < F x)
        if F (Function.update x b y) < F x then y else x b
      | none => x b := by rfl

@[simp]
theorem filterProposal_none [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) :
    filterProposal F x b none = x b := by rfl

theorem filterProposal_some_of_lt [DecidableEq B] {F : (∀ b, X b) → ℝ} {x : ∀ b, X b}
    {b : B} {y : X b} (hy : F (Function.update x b y) < F x) :
    filterProposal F x b (some y) = y := by
  rw [filterProposal_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)

theorem filterProposal_some_of_not_lt [DecidableEq B] {F : (∀ b, X b) → ℝ} {x : ∀ b, X b}
    {b : B} {y : X b} (hy : ¬ F (Function.update x b y) < F x) :
    filterProposal F x b (some y) = x b := by
  rw [filterProposal_def]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)

theorem singletonGain_filterProposal_eq [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (b : B) (raw : Option (X b)) :
    singletonGain F x b (filterProposal F x b raw) =
      match raw with | some y => max 0 (F x - F (Function.update x b y)) | none => 0 := by
  cases raw with
  | none => simp [filterProposal_none]
  | some y =>
    by_cases hy : F (Function.update x b y) < F x
    · rw [filterProposal_some_of_lt hy, singletonGain_def]
      exact (max_eq_right (sub_nonneg.mpr hy.le)).symm
    · rw [filterProposal_some_of_not_lt hy, singletonGain_self]
      exact (max_eq_left (sub_nonpos.mpr (not_lt.mp hy))).symm

theorem singletonGain_filterProposal_nonneg [DecidableEq B] (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (b : B) (raw : Option (X b)) :
    0 ≤ singletonGain F x b (filterProposal F x b raw) := by
  rw [singletonGain_filterProposal_eq]
  cases raw with
  | none => exact le_rfl
  | some y => exact le_max_left _ _

/-- Table of verified proposals obtained by filtering each entry of `raw` against base
artifact `x`. -/
noncomputable def filterProposals [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (raw : I → ∀ b : B, Option (X b)) : I → ∀ b : B, X b :=
  fun i b ↦ filterProposal F x b (raw i b)

theorem filterProposals_def [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (raw : I → ∀ b : B, Option (X b)) :
    filterProposals F x raw = fun i b ↦ filterProposal F x b (raw i b) := by rfl

@[simp, grind =]
theorem filterProposals_apply [DecidableEq B] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (raw : I → ∀ b : B, Option (X b)) (i : I) (b : B) :
    filterProposals F x raw i b = filterProposal F x b (raw i b) := by rfl

theorem singletonGain_filterProposals_nonneg [DecidableEq B] (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (raw : I → ∀ b : B, Option (X b)) (p : I × B) :
    0 ≤ singletonGain F x p.2 (filterProposals F x raw p.1 p.2) := by
  rw [filterProposals_apply]; exact singletonGain_filterProposal_nonneg F x p.2 (raw p.1 p.2)

theorem forall_mem_singletonGain_filterProposals_nonneg [DecidableEq B] (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (raw : I → ∀ b : B, Option (X b)) (M : Finset (I × B)) :
    ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (filterProposals F x raw p.1 p.2) :=
  fun p _ ↦ singletonGain_filterProposals_nonneg F x raw p

end Filtering

/-! ### 2. Exact Additivity on Independent Sets -/

section Additivity

variable {I B : Type*} {X : B → Type*}

private lemma singletonGain_eq_sum_factor_sub [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) (x : ∀ b, X b)
    (b₀ : B) (y : X b₀) :
    singletonGain F x b₀ y =
      ∑ a : A, (d.factor a (fun b ↦ x b.1) -
        d.factor a (fun b ↦ Function.update x b₀ y b.1)) := by
  rw [singletonGain_def, d.sum_eq x, d.sum_eq (Function.update x b₀ y),
    ← Finset.sum_sub_distrib]

private lemma factor_update_eq_of_not_mem_scope [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) (x : ∀ b, X b)
    {a : A} {b₀ : B} (hb₀ : b₀ ∉ d.scope a) (y : X b₀) :
    d.factor a (fun b ↦ Function.update x b₀ y b.1) = d.factor a (fun b ↦ x b.1) := by
  congr 1; ext b
  have hne : b.1 ≠ b₀ := fun h ↦ hb₀ (h ▸ b.2)
  exact Function.update_of_ne hne y x

private lemma card_filter_mem_scope_le_one [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {S : Finset (I × B)} (hS : IsMatching S)
    {J : Finset B} (hJ : G.IsIndepSet (J : Set B)) (hSJ : ∀ p ∈ S, p.2 ∈ J) (a : A) :
    (S.filter (fun p ↦ p.2 ∈ d.scope a)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
  rw [Finset.mem_filter] at hp hq
  have hsnd : p.2 = q.2 :=
    hcert.eq_of_mem_scope_and_indep hJ hp.2 hq.2 (hSJ p hp.1) (hSJ q hq.1)
  exact Prod.ext (hS.fst_eq_of_snd_eq hp.1 hq.1 hsnd) hsnd

/-- On any matching whose blocks lie in an independent set of a dependency certificate `G`,
applying all proposals simultaneously decreases the objective by the exact sum of their
singleton gains. -/
theorem sub_applyProposals_eq_totalSingletonGain_of_indep [DecidableEq B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b}
    {S : Finset (I × B)} (hS : IsMatching S) {Y : I → ∀ b : B, X b}
    {J : Finset B} (hJ : G.IsIndepSet (J : Set B)) (hSJ : ∀ p ∈ S, p.2 ∈ J) :
    F x - F (applyProposals x S Y) = totalSingletonGain F x S Y := by
  rw [d.sum_eq x, d.sum_eq (applyProposals x S Y), ← Finset.sum_sub_distrib,
    totalSingletonGain_def]
  have hrhs :
      ∑ p ∈ S, singletonGain F x p.2 (Y p.1 p.2) =
        ∑ a : A, ∑ p ∈ S,
          (d.factor a (fun b ↦ x b.1) -
            d.factor a (fun b ↦ Function.update x p.2 (Y p.1 p.2) b.1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ singletonGain_eq_sum_factor_sub d x p.2 (Y p.1 p.2)
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let Ta := S.filter (fun p ↦ p.2 ∈ d.scope a)
  have hsplit :
      ∑ p ∈ S, (d.factor a (fun b ↦ x b.1) -
          d.factor a (fun b ↦ Function.update x p.2 (Y p.1 p.2) b.1)) =
        ∑ p ∈ Ta, (d.factor a (fun b ↦ x b.1) -
          d.factor a (fun b ↦ Function.update x p.2 (Y p.1 p.2) b.1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.2 ∈ d.scope a)]
    have hzero :
        ∑ p ∈ S.filter (fun p ↦ p.2 ∉ d.scope a), (d.factor a (fun b ↦ x b.1) -
          d.factor a (fun b ↦ Function.update x p.2 (Y p.1 p.2) b.1)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        rw [factor_update_eq_of_not_mem_scope d x hp.2 (Y p.1 p.2), sub_self]
    rw [hzero, add_zero]
  rw [hsplit]
  have hcard : Ta.card ≤ 1 := card_filter_mem_scope_le_one d hcert hS hJ hSJ a
  by_cases hne : Ta.Nonempty
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
    have hp_mem : p ∈ S ∧ p.2 ∈ d.scope a := by
      have : p ∈ Ta := hp ▸ Finset.mem_singleton_self p
      simpa [Ta] using this
    rw [hp, Finset.sum_singleton]
    have hscope_eq :
        (fun b : d.scope a ↦ applyProposals x S Y b.1) =
          (fun b : d.scope a ↦ Function.update x p.2 (Y p.1 p.2) b.1) := by
      ext b
      by_cases hb : b.1 = p.2
      · rw [hb, Function.update_self]
        exact applyProposals_eq_of_mem hS (by simpa [hb] using hp_mem.1)
      · rw [Function.update_of_ne hb]
        refine applyProposals_eq_self fun j hj ↦ ?_
        have hj_Ta : (j, b.1) ∈ Ta := Finset.mem_filter.mpr ⟨hj, b.2⟩
        rw [hp, Finset.mem_singleton] at hj_Ta
        exact hb (congrArg Prod.snd hj_Ta)
    rw [hscope_eq]
  · have hemp : Ta = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.sum_empty]
    have hscope_eq :
        (fun b : d.scope a ↦ applyProposals x S Y b.1) = (fun b : d.scope a ↦ x b.1) := by
      ext b
      refine applyProposals_eq_self fun j hj ↦ ?_
      have hj_Ta : (j, b.1) ∈ Ta := Finset.mem_filter.mpr ⟨hj, b.2⟩
      rw [hemp] at hj_Ta
      exact Finset.notMem_empty _ hj_Ta
    rw [hscope_eq, sub_self]

/-- Exact additivity on the subset of proposals of a matching `M` whose blocks lie in an
independent set `J` of a dependency certificate `G`. -/
theorem sub_applyProposals_restrictMatching_eq [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) {Y : I → ∀ b : B, X b} {J : Finset B}
    (hJ : G.IsIndepSet (J : Set B)) :
    F x - F (applyProposals x (restrictMatching M J) Y) = indepSetScore F x M Y J := by
  rw [indepSetScore_eq_totalSingletonGain]
  exact sub_applyProposals_eq_totalSingletonGain_of_indep d hcert (hM.restrictMatching J) hJ
    fun _ hp ↦ (mem_restrictMatching_iff.mp hp).2

/-- The interaction surplus of any matching whose blocks form an independent set of a
dependency certificate `G` is zero. -/
theorem interactionSurplus_eq_zero_of_indep [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {S : Finset (I × B)}
    (hS : IsMatching S) {Y : I → ∀ b : B, X b}
    (hind : G.IsIndepSet ((S.image Prod.snd : Finset B) : Set B)) :
    interactionSurplus F x S Y = 0 := by
  rw [interactionSurplus_def,
    sub_applyProposals_eq_totalSingletonGain_of_indep d hcert hS hind
      fun p hp ↦ Finset.mem_image_of_mem _ hp,
    sub_self]

end Additivity

/-! ### 3. Certified Fractional Merge Rule -/

section FractionalMerge

variable {I B : Type*} {X : B → Type*}

/-- The finset of independent sets of `G` receiving strictly positive weight under `γ`. -/
noncomputable def supportIndepSets [Fintype B] (G : SimpleGraph B) (γ : Finset B → ℝ) :
    Finset (Finset B) :=
  let _ := Classical.decPred (fun J : Finset B ↦ 0 < γ J)
  G.indepSets.filter (fun J ↦ 0 < γ J)

theorem supportIndepSets_def [Fintype B] (G : SimpleGraph B) (γ : Finset B → ℝ)
    [DecidablePred (fun J : Finset B ↦ 0 < γ J)] :
    supportIndepSets G γ = G.indepSets.filter (fun J ↦ 0 < γ J) := by
  dsimp [supportIndepSets]
  exact congrArg (fun inst ↦ @Finset.filter _ _ inst G.indepSets) (Subsingleton.elim _ _)

@[simp, grind =]
theorem mem_supportIndepSets_iff [Fintype B] {G : SimpleGraph B} {γ : Finset B → ℝ}
    {J : Finset B} : J ∈ supportIndepSets G γ ↔ G.IsIndepSet (J : Set B) ∧ 0 < γ J := by
  classical
  rw [supportIndepSets_def, Finset.mem_filter, SimpleGraph.mem_indepSets_iff]

theorem supportIndepSets_subset_indepSets [Fintype B] (G : SimpleGraph B)
    (γ : Finset B → ℝ) : supportIndepSets G γ ⊆ G.indepSets := fun _ hJ ↦
  SimpleGraph.mem_indepSets_iff.mpr (mem_supportIndepSets_iff.mp hJ).1

theorem supportIndepSets_nonempty [Fintype B] [Nonempty B] {G : SimpleGraph B}
    {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) :
    (supportIndepSets G γ).Nonempty := by
  obtain ⟨b⟩ := ‹Nonempty B›
  by_contra hemp
  have hzero : ∀ J ∈ G.indepSets, γ J = 0 := fun J hJ ↦ by
    have hnot : ¬ 0 < γ J := fun hpos ↦
      hemp ⟨J, mem_supportIndepSets_iff.mpr ⟨SimpleGraph.mem_indepSets_iff.mp hJ, hpos⟩⟩
    exact le_antisymm (not_lt.mp hnot) (hγ.nonneg hJ)
  have hvw0 : G.vertexWeight γ b = 0 := by
    rw [SimpleGraph.vertexWeight_def]
    exact Finset.sum_eq_zero fun J hJ ↦ by
      rw [Set.Finite.mem_toFinset] at hJ
      exact hzero J (SimpleGraph.mem_indepSets_iff.mpr hJ.1)
  linarith [hγ.one_le_vertexWeight b]

theorem one_le_totalWeight_of_nonempty [Fintype B] [Nonempty B] {G : SimpleGraph B}
    {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) : 1 ≤ G.totalWeight γ := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact (hγ.one_le_vertexWeight b).trans (G.vertexWeight_le_totalWeight hγ.1 b)

theorem totalWeight_pos_of_nonempty [Fintype B] [Nonempty B] {G : SimpleGraph B}
    {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) : 0 < G.totalWeight γ :=
  lt_of_lt_of_le zero_lt_one (one_le_totalWeight_of_nonempty hγ)

/-- An independent set in the positive support of `γ` maximizing `indepSetScore F x M Y`,
defaulting to `∅` when the support is empty. -/
noncomputable def safeIndepSet [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) : Finset B :=
  let _ := Classical.dec (supportIndepSets G γ).Nonempty
  if h : (supportIndepSets G γ).Nonempty then
    Classical.choose
      (Finset.exists_max_image (supportIndepSets G γ) (indepSetScore F x M Y) h)
  else ∅

theorem safeIndepSet_def [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) :
    safeIndepSet G F x M Y γ =
      let _ := Classical.dec (supportIndepSets G γ).Nonempty
      if h : (supportIndepSets G γ).Nonempty then
        Classical.choose
          (Finset.exists_max_image (supportIndepSets G γ) (indepSetScore F x M Y) h)
      else ∅ := by rfl

theorem safeIndepSet_mem_support [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) (h : (supportIndepSets G γ).Nonempty) :
    safeIndepSet G F x M Y γ ∈ supportIndepSets G γ := by
  rw [safeIndepSet_def]; dsimp only; split_ifs
  exact (Classical.choose_spec
    (Finset.exists_max_image (supportIndepSets G γ) (indepSetScore F x M Y) h)).1

theorem safeIndepSet_mem_support_of_isFractionalColoring [Fintype B] [Nonempty B] [DecidableEq B]
    {G : SimpleGraph B} (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) :
    safeIndepSet G F x M Y γ ∈ supportIndepSets G γ :=
  safeIndepSet_mem_support G F x M Y γ (supportIndepSets_nonempty hγ)

theorem safeIndepSet_isIndepSet [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) : G.IsIndepSet (safeIndepSet G F x M Y γ : Set B) := by
  by_cases h : (supportIndepSets G γ).Nonempty
  · exact (mem_supportIndepSets_iff.mp (safeIndepSet_mem_support G F x M Y γ h)).1
  · rw [safeIndepSet_def]; dsimp only; split_ifs
    exact SimpleGraph.mem_indepSets_iff.mp G.empty_mem_indepSets

theorem indepSetScore_le_safeIndepSet [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) {J : Finset B} (hJ : J ∈ supportIndepSets G γ) :
    indepSetScore F x M Y J ≤ indepSetScore F x M Y (safeIndepSet G F x M Y γ) := by
  have hne : (supportIndepSets G γ).Nonempty := ⟨J, hJ⟩
  rw [safeIndepSet_def]; dsimp only; split_ifs
  exact (Classical.choose_spec
    (Finset.exists_max_image (supportIndepSets G γ) (indepSetScore F x M Y) hne)).2 J hJ

/-- The safe candidate artifact formed by applying the proposals of `M` whose blocks lie in
`safeIndepSet G F x M Y γ`. -/
noncomputable def safeCandidate [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) : ∀ b, X b :=
  applyProposals x (restrictMatching M (safeIndepSet G F x M Y γ)) Y

theorem safeCandidate_def [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) :
    safeCandidate G F x M Y γ =
      applyProposals x (restrictMatching M (safeIndepSet G F x M Y γ)) Y := by rfl

theorem sub_safeCandidate_eq [Fintype B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) (Y : I → ∀ b : B, X b) (γ : Finset B → ℝ) :
    F x - F (safeCandidate G F x M Y γ) =
      indepSetScore F x M Y (safeIndepSet G F x M Y γ) := by
  rw [safeCandidate_def]
  exact sub_applyProposals_restrictMatching_eq d hcert hM (safeIndepSet_isIndepSet G F x M Y γ)

private lemma vertexWeight_eq_sum_indepSets_ite [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (γ : Finset B → ℝ) (b : B) :
    G.vertexWeight γ b = ∑ J ∈ G.indepSets, if b ∈ J then γ J else 0 := by
  rw [SimpleGraph.vertexWeight_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext J; simp [SimpleGraph.mem_indepSets_iff]

private lemma sum_indepSets_mul_indepSetScore_eq [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) (γ : Finset B → ℝ) :
    ∑ J ∈ G.indepSets, γ J * indepSetScore F x M Y J =
      ∑ p ∈ M, G.vertexWeight γ p.2 * singletonGain F x p.2 (Y p.1 p.2) := by
  calc
    ∑ J ∈ G.indepSets, γ J * indepSetScore F x M Y J
        = ∑ J ∈ G.indepSets, γ J *
            ∑ p ∈ M, (if p.2 ∈ J then singletonGain F x p.2 (Y p.1 p.2) else 0) :=
          Finset.sum_congr rfl fun J _ ↦ by
            rw [indepSetScore_def, restrictMatching_def, Finset.sum_filter]
    _ = ∑ J ∈ G.indepSets, ∑ p ∈ M,
          (if p.2 ∈ J then γ J * singletonGain F x p.2 (Y p.1 p.2) else 0) :=
          Finset.sum_congr rfl fun J _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    _ = ∑ p ∈ M, ∑ J ∈ G.indepSets,
          (if p.2 ∈ J then γ J * singletonGain F x p.2 (Y p.1 p.2) else 0) := Finset.sum_comm
    _ = ∑ p ∈ M, G.vertexWeight γ p.2 * singletonGain F x p.2 (Y p.1 p.2) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [vertexWeight_eq_sum_indepSets_ite, Finset.sum_mul]
            exact Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> simp

/-- Double-sum inequality relating the total verified singleton gain to the total weight of a
fractional coloring `γ` times any upper bound on the independent-set scores in the positive
support of `γ`. -/
theorem totalSingletonGain_le_totalWeight_mul_maxScore [Fintype B] [DecidableEq B]
    {G : SimpleGraph B} {F : (∀ b, X b) → ℝ} {x : ∀ b, X b} {M : Finset (I × B)}
    {Y : I → ∀ b : B, X b} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) {maxScore : ℝ}
    (hmax : ∀ J ∈ supportIndepSets G γ, indepSetScore F x M Y J ≤ maxScore) :
    totalSingletonGain F x M Y ≤ G.totalWeight γ * maxScore := by
  have hleft : totalSingletonGain F x M Y ≤
      ∑ p ∈ M, G.vertexWeight γ p.2 * singletonGain F x p.2 (Y p.1 p.2) := by
    rw [totalSingletonGain_def]
    exact Finset.sum_le_sum fun p hp ↦ by
      simpa using mul_le_mul_of_nonneg_right (hγ.one_le_vertexWeight p.2) (hg p hp)
  have hright :
      ∑ J ∈ G.indepSets, γ J * indepSetScore F x M Y J ≤ G.totalWeight γ * maxScore := by
    rw [SimpleGraph.totalWeight_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    rcases (hγ.nonneg hJ).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left
        (hmax J (mem_supportIndepSets_iff.mpr ⟨SimpleGraph.mem_indepSets_iff.mp hJ, hpos⟩))
        hpos.le
  rw [← sum_indepSets_mul_indepSetScore_eq] at hleft
  exact hleft.trans hright

/-- Certified gain retention for any maximizer `J₀` in the positive support of a fractional
coloring `γ`. -/
theorem fractionalMerge_bound_of_isMax [Fintype B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) {Y : I → ∀ b : B, X b} {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2))
    {J₀ : Finset B} (hJ₀ : J₀ ∈ supportIndepSets G γ)
    (hmax : ∀ J ∈ supportIndepSets G γ, indepSetScore F x M Y J ≤ indepSetScore F x M Y J₀) :
    (G.totalWeight γ)⁻¹ * totalSingletonGain F x M Y ≤
        F x - F (applyProposals x (restrictMatching M J₀) Y) ∧
      0 ≤ (G.totalWeight γ)⁻¹ * totalSingletonGain F x M Y := by
  have hJ₀_indep : G.IsIndepSet (J₀ : Set B) := (mem_supportIndepSets_iff.mp hJ₀).1
  have hγJ₀_pos : 0 < γ J₀ := (mem_supportIndepSets_iff.mp hJ₀).2
  have htot_pos : 0 < G.totalWeight γ := by
    rw [SimpleGraph.totalWeight_def]
    exact lt_of_lt_of_le hγJ₀_pos <| Finset.single_le_sum (fun J hJ ↦ hγ.nonneg hJ)
      (SimpleGraph.mem_indepSets_iff.mpr hJ₀_indep)
  have hscaled := mul_le_mul_of_nonneg_left
    (totalSingletonGain_le_totalWeight_mul_maxScore hγ hg hmax) (inv_nonneg.mpr htot_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ htot_pos.ne', one_mul,
    ← sub_applyProposals_restrictMatching_eq d hcert hM hJ₀_indep] at hscaled
  exact ⟨hscaled, mul_nonneg (inv_nonneg.mpr htot_pos.le) (totalSingletonGain_nonneg hg)⟩

/-- Certified gain retention: for any feasible fractional coloring `γ`, the safe fractional
merge retains at least a `(G.totalWeight γ)⁻¹` fraction of the total verified singleton
gain. -/
theorem fractionalMerge_bound [Fintype B] [Nonempty B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) {Y : I → ∀ b : B, X b} {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ)
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) :
    (G.totalWeight γ)⁻¹ * totalSingletonGain F x M Y ≤
        F x - F (safeCandidate G F x M Y γ) ∧
      0 ≤ (G.totalWeight γ)⁻¹ * totalSingletonGain F x M Y := by
  rw [safeCandidate_def]
  exact fractionalMerge_bound_of_isMax d hcert hM hγ hg
    (safeIndepSet_mem_support_of_isFractionalColoring F x M Y hγ)
    fun J hJ ↦ indepSetScore_le_safeIndepSet G F x M Y γ hJ

/-- Specialization of certified gain retention to an optimal fractional coloring attaining the
fractional chromatic number `G.fractionalChromaticNumber`. -/
theorem exists_optimal_fractionalMerge_bound [Fintype B] [Nonempty B] [DecidableEq B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b}
    {M : Finset (I × B)} (hM : IsMatching M) {Y : I → ∀ b : B, X b}
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) :
    ∃ γ : Finset B → ℝ,
      G.IsFractionalColoring γ ∧
      G.totalWeight γ = G.fractionalChromaticNumber ∧
      (G.fractionalChromaticNumber)⁻¹ * totalSingletonGain F x M Y ≤
        F x - F (safeCandidate G F x M Y γ) := by
  obtain ⟨γ, hγ, htot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  exact ⟨γ, hγ, htot, htot ▸ (fractionalMerge_bound d hcert hM hγ hg).1⟩

end FractionalMerge

/-! ### 4. Ordinary-Color Guarantee and Separable Case -/

section OrdinaryColorAndSeparable

variable {I B : Type*} {X : B → Type*}

/-- Certified gain retention via the integral weight function associated to a proper vertex
coloring `C`. -/
theorem integralColoring_merge_bound [Fintype B] [Nonempty B] [DecidableEq B] {A α : Type*}
    [Fintype A] [Fintype α] {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) (C : G.Coloring α)
    {x : ∀ b, X b} {M : Finset (I × B)} (hM : IsMatching M) {Y : I → ∀ b : B, X b}
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) :
    ((Fintype.card α : ℝ))⁻¹ * totalSingletonGain F x M Y ≤
      F x - F (safeCandidate G F x M Y C.integralWeight) := by
  have hγ := C.isFractionalColoring_integralWeight
  have hinv : ((Fintype.card α : ℝ))⁻¹ ≤ (G.totalWeight C.integralWeight)⁻¹ :=
    inv_anti₀ (totalWeight_pos_of_nonempty hγ) C.totalWeight_integralWeight_le
  exact (mul_le_mul_of_nonneg_right hinv (totalSingletonGain_nonneg hg)).trans
    (fractionalMerge_bound d hcert hM hγ hg).1

/-- A color in `α` whose color class maximizes `indepSetScore F x M Y`. -/
noncomputable def bestColorClass [Fintype B] [DecidableEq B] (G : SimpleGraph B) {α : Type*}
    [Fintype α] [Nonempty α] (C : G.Coloring α) (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) : α :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset α)
      (fun c ↦ indepSetScore F x M Y (C.colorClassFinset c)) Finset.univ_nonempty)

theorem bestColorClass_def [Fintype B] [DecidableEq B] (G : SimpleGraph B) {α : Type*}
    [Fintype α] [Nonempty α] (C : G.Coloring α) (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    bestColorClass G C F x M Y =
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset α)
          (fun c ↦ indepSetScore F x M Y (C.colorClassFinset c)) Finset.univ_nonempty) := by rfl

theorem indepSetScore_le_bestColorClass [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    {α : Type*} [Fintype α] [Nonempty α] (C : G.Coloring α) (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b) (c : α) :
    indepSetScore F x M Y (C.colorClassFinset c) ≤
      indepSetScore F x M Y (C.colorClassFinset (bestColorClass G C F x M Y)) := by
  rw [bestColorClass_def]
  exact (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset α)
      (fun c' ↦ indepSetScore F x M Y (C.colorClassFinset c')) Finset.univ_nonempty)).2
    c (Finset.mem_univ c)

/-- Candidate obtained by applying the verified proposals whose blocks lie in the highest-scoring
color class of a proper coloring `C`. -/
noncomputable def bestColorCandidate [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    {α : Type*} [Fintype α] [Nonempty α] (C : G.Coloring α) (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b) : ∀ b, X b :=
  applyProposals x (restrictMatching M (C.colorClassFinset (bestColorClass G C F x M Y))) Y

theorem bestColorCandidate_def [Fintype B] [DecidableEq B] (G : SimpleGraph B) {α : Type*}
    [Fintype α] [Nonempty α] (C : G.Coloring α) (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    bestColorCandidate G C F x M Y =
      applyProposals x
        (restrictMatching M (C.colorClassFinset (bestColorClass G C F x M Y))) Y := by rfl

theorem sub_bestColorCandidate_eq [Fintype B] [DecidableEq B] {A α : Type*} [Fintype A]
    [Fintype α] [Nonempty α] {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) (C : G.Coloring α)
    {x : ∀ b, X b} {M : Finset (I × B)} (hM : IsMatching M) (Y : I → ∀ b : B, X b) :
    F x - F (bestColorCandidate G C F x M Y) =
      indepSetScore F x M Y (C.colorClassFinset (bestColorClass G C F x M Y)) := by
  rw [bestColorCandidate_def]
  exact sub_applyProposals_restrictMatching_eq d hcert hM
    (C.isIndepSet_colorClassFinset (bestColorClass G C F x M Y))

theorem sum_indepSetScore_colorClassFinset_eq [Fintype B] [DecidableEq B]
    {G : SimpleGraph B} {α : Type*} [Fintype α] (C : G.Coloring α) (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    ∑ c : α, indepSetScore F x M Y (C.colorClassFinset c) = totalSingletonGain F x M Y := by
  classical
  calc
    ∑ c : α, indepSetScore F x M Y (C.colorClassFinset c)
        = ∑ c : α, ∑ p ∈ M,
            if C p.2 = c then singletonGain F x p.2 (Y p.1 p.2) else 0 :=
          Finset.sum_congr rfl fun c _ ↦ by
            rw [indepSetScore_def, restrictMatching_def, Finset.sum_filter]
            exact Finset.sum_congr rfl fun p _ ↦ by simp [C.mem_colorClassFinset_iff]
    _ = ∑ p ∈ M, ∑ c : α,
          if C p.2 = c then singletonGain F x p.2 (Y p.1 p.2) else 0 := Finset.sum_comm
    _ = ∑ p ∈ M, singletonGain F x p.2 (Y p.1 p.2) :=
          Finset.sum_congr rfl fun p _ ↦ by simp
    _ = totalSingletonGain F x M Y := (totalSingletonGain_def F x M Y).symm

/-- Ordinary-color guarantee: selecting the highest-scoring color class of a proper coloring
`C : G.Coloring α` retains at least a `(Fintype.card α)⁻¹` fraction of the total verified
singleton gain. -/
theorem ordinaryColor_bound [Fintype B] [DecidableEq B] {A α : Type*} [Fintype A]
    [Fintype α] [Nonempty α] {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) (C : G.Coloring α)
    {x : ∀ b, X b} {M : Finset (I × B)} (hM : IsMatching M) (Y : I → ∀ b : B, X b) :
    ((Fintype.card α : ℝ))⁻¹ * totalSingletonGain F x M Y ≤
      F x - F (bestColorCandidate G C F x M Y) := by
  have hsum : totalSingletonGain F x M Y ≤
      (Fintype.card α : ℝ) *
        indepSetScore F x M Y (C.colorClassFinset (bestColorClass G C F x M Y)) := by
    calc
      totalSingletonGain F x M Y
          = ∑ c : α, indepSetScore F x M Y (C.colorClassFinset c) :=
            (sum_indepSetScore_colorClassFinset_eq C F x M Y).symm
      _ ≤ ∑ _c : α, indepSetScore F x M Y (C.colorClassFinset (bestColorClass G C F x M Y)) :=
          Finset.sum_le_sum fun c _ ↦ indepSetScore_le_bestColorClass G C F x M Y c
      _ = (Fintype.card α : ℝ) *
            indepSetScore F x M Y (C.colorClassFinset (bestColorClass G C F x M Y)) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul,
    ← sub_bestColorCandidate_eq d hcert C hM Y] at hscaled
  exact hscaled

/-- When gains are nonnegative and `B` is nonempty, `bestColorCandidate` achieves the exact
same objective reduction as `safeCandidate` applied to `C.integralWeight`. -/
theorem sub_bestColorCandidate_eq_sub_safeCandidate_integralWeight [Fintype B] [Nonempty B]
    [DecidableEq B] {A α : Type*} [Fintype A] [Fintype α] [Nonempty α]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) (C : G.Coloring α) {x : ∀ b, X b}
    {M : Finset (I × B)} (hM : IsMatching M) {Y : I → ∀ b : B, X b}
    (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) :
    F x - F (bestColorCandidate G C F x M Y) =
      F x - F (safeCandidate G F x M Y C.integralWeight) := by
  rw [sub_bestColorCandidate_eq d hcert C hM Y, sub_safeCandidate_eq d hcert hM Y]
  refine le_antisymm ?_ ?_
  · let c₀ := bestColorClass G C F x M Y
    by_cases hc₀ : (C.colorClassFinset c₀).Nonempty
    · exact indepSetScore_le_safeIndepSet G F x M Y C.integralWeight <|
        mem_supportIndepSets_iff.mpr ⟨C.isIndepSet_colorClassFinset c₀, by
          rw [(C.integralWeight_eq_one_iff _).mpr ⟨c₀, rfl, hc₀⟩]; exact zero_lt_one⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hc₀, indepSetScore_empty]
      exact indepSetScore_nonneg hg _
  · have hmem := safeIndepSet_mem_support_of_isFractionalColoring F x M Y
      C.isFractionalColoring_integralWeight
    have h1 : C.integralWeight (safeIndepSet G F x M Y C.integralWeight) = 1 :=
      (C.isIntegralColoring_integralWeight.zero_or_one
        (supportIndepSets_subset_indepSets G C.integralWeight hmem)).resolve_left
        (mem_supportIndepSets_iff.mp hmem).2.ne'
    obtain ⟨c, hc_eq, _⟩ := (C.integralWeight_eq_one_iff _).mp h1
    rw [hc_eq]
    exact indepSetScore_le_bestColorClass G C F x M Y c

/-- Separable case: when the edgeless graph `⊥` is a valid dependency certificate on a nonempty
finite block set, its fractional chromatic number is `1` and applying all proposals simultaneously
retains the exact sum of verified singleton gains. -/
theorem separable_merge_eq [Fintype B] [Nonempty B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    (hcert : d.IsDependencyCertificate (⊥ : SimpleGraph B)) {x : ∀ b, X b}
    {M : Finset (I × B)} (hM : IsMatching M) (Y : I → ∀ b : B, X b) :
    (⊥ : SimpleGraph B).fractionalChromaticNumber = 1 ∧
      F x - F (applyProposals x M Y) = totalSingletonGain F x M Y := by
  refine ⟨SimpleGraph.fractionalChromaticNumber_bot_of_nonempty, ?_⟩
  have huniv : (⊥ : SimpleGraph B).IsIndepSet ((Finset.univ : Finset B) : Set B) :=
    fun _ _ _ _ _ hadj ↦ hadj
  exact sub_applyProposals_eq_totalSingletonGain_of_indep d hcert hM huniv
    fun p _ ↦ Finset.mem_univ p.2

end OrdinaryColorAndSeparable

/-! ### 5. Optimistic Integration and Round Procedure -/

section Optimistic

variable {I B : Type*} {X : B → Type*}

/-- The full-union candidate obtained by applying all proposals in `M` simultaneously to `x`. -/
noncomputable def fullUnionCandidate (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) : ∀ b, X b :=
  applyProposals x M Y

theorem fullUnionCandidate_def (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b) :
    fullUnionCandidate x M Y = applyProposals x M Y := by rfl

@[simp, grind =]
theorem fullUnionCandidate_apply (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (b : B) : fullUnionCandidate x M Y b = applyProposals x M Y b := by rfl

/-- Optimistic integration candidate: chooses the full-union candidate when it is valid and
strictly improves on `safeCandidate`, and otherwise chooses `safeCandidate`. -/
noncomputable def optimisticCandidate [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) (unionValid : Prop) [Decidable unionValid] : ∀ b, X b :=
  let _ := Classical.dec (F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ))
  if unionValid ∧ F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ) then
    fullUnionCandidate x M Y
  else safeCandidate G F x M Y γ

theorem optimisticCandidate_def [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) (unionValid : Prop) [Decidable unionValid] :
    optimisticCandidate G F x M Y γ unionValid =
      let _ := Classical.dec (F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ))
      if unionValid ∧ F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ) then
        fullUnionCandidate x M Y
      else safeCandidate G F x M Y γ := by rfl

theorem optimisticCandidate_of_not_valid [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) {unionValid : Prop} [Decidable unionValid] (hnot : ¬ unionValid) :
    optimisticCandidate G F x M Y γ unionValid = safeCandidate G F x M Y γ := by
  rw [optimisticCandidate_def]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h.1)

theorem optimisticCandidate_of_valid_of_lt [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) {unionValid : Prop} [Decidable unionValid] (hval : unionValid)
    (hlt : F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ)) :
    optimisticCandidate G F x M Y γ unionValid = fullUnionCandidate x M Y := by
  rw [optimisticCandidate_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hval, hlt⟩)

theorem optimisticCandidate_of_le [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) (unionValid : Prop) [Decidable unionValid]
    (hle : F (safeCandidate G F x M Y γ) ≤ F (fullUnionCandidate x M Y)) :
    optimisticCandidate G F x M Y γ unionValid = safeCandidate G F x M Y γ := by
  rw [optimisticCandidate_def]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le_of_gt h.2) hle)

theorem optimisticCandidate_le_safeCandidate [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) (unionValid : Prop) [Decidable unionValid] :
    F (optimisticCandidate G F x M Y γ unionValid) ≤ F (safeCandidate G F x M Y γ) := by
  by_cases h : unionValid ∧ F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ)
  · rw [optimisticCandidate_of_valid_of_lt G F x M Y γ h.1 h.2]; exact h.2.le
  · rw [optimisticCandidate_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

theorem optimisticCandidate_le_fullUnionCandidate_of_valid [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) (γ : Finset B → ℝ) {unionValid : Prop} [Decidable unionValid]
    (hval : unionValid) :
    F (optimisticCandidate G F x M Y γ unionValid) ≤ F (fullUnionCandidate x M Y) := by
  by_cases hlt : F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ)
  · rw [optimisticCandidate_of_valid_of_lt G F x M Y γ hval hlt]
  · have hle : F (safeCandidate G F x M Y γ) ≤ F (fullUnionCandidate x M Y) := not_lt.mp hlt
    rw [optimisticCandidate_of_le G F x M Y γ unionValid hle]
    exact hle

/-- The objective gain of the full-union candidate as an element of `WithBot ℝ`, taking value
`⊥` when the full union is invalid. -/
noncomputable def optimisticUnionGain (F : (∀ b, X b) → ℝ) (x : ∀ b, X b)
    (M : Finset (I × B)) (Y : I → ∀ b : B, X b) (unionValid : Prop)
    [Decidable unionValid] : WithBot ℝ :=
  if unionValid then ((F x - F (fullUnionCandidate x M Y) : ℝ) : WithBot ℝ) else ⊥

theorem optimisticUnionGain_def (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) (unionValid : Prop) [Decidable unionValid] :
    optimisticUnionGain F x M Y unionValid =
      if unionValid then ((F x - F (fullUnionCandidate x M Y) : ℝ) : WithBot ℝ) else ⊥ := by rfl

@[simp]
theorem optimisticUnionGain_of_pos (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) {unionValid : Prop} [Decidable unionValid] (h : unionValid) :
    optimisticUnionGain F x M Y unionValid =
      ((F x - F (fullUnionCandidate x M Y) : ℝ) : WithBot ℝ) := by
  rw [optimisticUnionGain_def]; exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

@[simp]
theorem optimisticUnionGain_of_neg (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (Y : I → ∀ b : B, X b) {unionValid : Prop} [Decidable unionValid] (h : ¬ unionValid) :
    optimisticUnionGain F x M Y unionValid = ⊥ := by
  rw [optimisticUnionGain_def]; exact ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

/-- When the full union is valid, optimistic integration achieves the maximum of the safe gain
and the full-union gain. -/
theorem optimistic_gain_eq_max [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) {unionValid : Prop} [Decidable unionValid] (hval : unionValid) :
    F x - F (optimisticCandidate G F x M Y γ unionValid) =
      max (F x - F (safeCandidate G F x M Y γ)) (F x - F (fullUnionCandidate x M Y)) := by
  by_cases hlt : F (fullUnionCandidate x M Y) < F (safeCandidate G F x M Y γ)
  · rw [optimisticCandidate_of_valid_of_lt G F x M Y γ hval hlt]
    exact (max_eq_right (sub_le_sub_left hlt.le (F x))).symm
  · have hle : F (safeCandidate G F x M Y γ) ≤ F (fullUnionCandidate x M Y) := not_lt.mp hlt
    rw [optimisticCandidate_of_le G F x M Y γ unionValid hle]
    exact (max_eq_left (sub_le_sub_left hle (F x))).symm

/-- Optimistic integration gain identity in `WithBot ℝ`, covering both valid and invalid full
unions. -/
theorem optimistic_gain_eq_max_withBot [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B)) (Y : I → ∀ b : B, X b)
    (γ : Finset B → ℝ) (unionValid : Prop) [Decidable unionValid] :
    ((F x - F (optimisticCandidate G F x M Y γ unionValid) : ℝ) : WithBot ℝ) =
      max ((F x - F (safeCandidate G F x M Y γ) : ℝ) : WithBot ℝ)
        (optimisticUnionGain F x M Y unionValid) := by
  by_cases hval : unionValid
  · rw [optimisticUnionGain_of_pos F x M Y hval, optimistic_gain_eq_max G F x M Y γ hval,
      WithBot.coe_max]
  · rw [optimisticUnionGain_of_neg F x M Y hval,
      optimisticCandidate_of_not_valid G F x M Y γ hval, max_eq_left bot_le]

/-- Optimistic integration preserves the certified fractional-merge guarantee while achieving at
least as much objective reduction as the safe candidate. -/
theorem optimistic_gain_bound [Fintype B] [Nonempty B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) {Y : I → ∀ b : B, X b} {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2))
    (unionValid : Prop) [Decidable unionValid] :
    (G.totalWeight γ)⁻¹ * totalSingletonGain F x M Y ≤
        F x - F (safeCandidate G F x M Y γ) ∧
      F x - F (safeCandidate G F x M Y γ) ≤
        F x - F (optimisticCandidate G F x M Y γ unionValid) :=
  ⟨(fractionalMerge_bound d hcert hM hγ hg).1,
    sub_le_sub_left (optimisticCandidate_le_safeCandidate G F x M Y γ unionValid) (F x)⟩

theorem le_sub_optimisticCandidate [Fintype B] [Nonempty B] [DecidableEq B] {A : Type*}
    [Fintype A] {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) {Y : I → ∀ b : B, X b} {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2))
    (unionValid : Prop) [Decidable unionValid] :
    (G.totalWeight γ)⁻¹ * totalSingletonGain F x M Y ≤
      F x - F (optimisticCandidate G F x M Y γ unionValid) :=
  let h := optimistic_gain_bound d hcert hM hγ hg unionValid
  h.1.trans h.2

/-- One round of the optimistic integration method: filter raw proposals against the common
base artifact `x` and apply optimistic candidate selection using fractional coloring `γ`. -/
noncomputable def optimisticRound [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (raw : I → ∀ b : B, Option (X b)) (γ : Finset B → ℝ) (unionValid : Prop)
    [Decidable unionValid] : ∀ b, X b :=
  let Y := filterProposals F x raw
  optimisticCandidate G F x M Y γ unionValid

theorem optimisticRound_def [Fintype B] [DecidableEq B] (G : SimpleGraph B)
    (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (M : Finset (I × B))
    (raw : I → ∀ b : B, Option (X b)) (γ : Finset B → ℝ) (unionValid : Prop)
    [Decidable unionValid] :
    optimisticRound G F x M raw γ unionValid =
      optimisticCandidate G F x M (filterProposals F x raw) γ unionValid := by rfl

/-- Per-round certified progress guarantee for one round of optimistic integration. -/
theorem optimisticRound_bound [Fintype B] [Nonempty B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) (raw : I → ∀ b : B, Option (X b)) {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) (unionValid : Prop) [Decidable unionValid] :
    (G.totalWeight γ)⁻¹ * totalSingletonGain F x M (filterProposals F x raw) ≤
        F x - F (optimisticRound G F x M raw γ unionValid) ∧
      0 ≤ (G.totalWeight γ)⁻¹ * totalSingletonGain F x M (filterProposals F x raw) := by
  have hg := forall_mem_singletonGain_filterProposals_nonneg F x raw M
  have hpos := totalWeight_pos_of_nonempty hγ
  rw [optimisticRound_def]
  exact ⟨le_sub_optimisticCandidate d hcert hM hγ hg unionValid,
    mul_nonneg (inv_nonneg.mpr hpos.le) (totalSingletonGain_nonneg hg)⟩

theorem optimisticRound_le_base [Fintype B] [Nonempty B] [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {x : ∀ b, X b} {M : Finset (I × B)}
    (hM : IsMatching M) (raw : I → ∀ b : B, Option (X b)) {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) (unionValid : Prop) [Decidable unionValid] :
    F (optimisticRound G F x M raw γ unionValid) ≤ F x := by
  have h := optimisticRound_bound (x := x) d hcert hM raw hγ unionValid
  linarith

end Optimistic

end Papers.arxiv_2610_30074
