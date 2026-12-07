module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan Nageswaran, Prakash Narayan,
   "List Privacy Under Function Recoverability", arXiv:2307.05828,
   https://arxiv.org/abs/2307.05828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05828.MaximizerProperties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Slice Concavity, Single-Crossing, and Maximizer Breakpoints

Global cardinality monotonicity, canonical transition breakpoints `maximizerBreakpoint`, and sharp
interior counterexamples (`Fin 5 → Fin 3`) for maximizers and fixed-cardinality slice maxima
`cardSliceMax` of the list-privacy converse objective `upperBoundObj`.

## Main declarations

* `cardSliceMax_concave_nat`: discrete concavity of `cardSliceMax` in the slice
  cardinality `m`.
* `Papers.arxiv_2307_05828.cardSliceMax_le_imp_of_le`,
  `Papers.arxiv_2307_05828.cardSliceMax_le_succ_imp_of_le`: general and adjacent single-crossing of
  `cardSliceMax` in `ρ ∈ [0, 1]`.
* `maximizerBreakpoint`, `maximizerBreakpoint_mem_Icc`,
  `Papers.arxiv_2307_05828.maximizerBreakpoint_mono`: canonical breakpoints `ρ_j ∈ [0, 1]` and their
  monotonicity in `j`.
* `Papers.arxiv_2307_05828.cardSliceMax_eq_one_sub_listPrivacyUpperBound_of_mem_Icc`,
  `Papers.arxiv_2307_05828.exists_isLambdaMaximizer_card_eq_sub_of_mem_Icc`,
  `Papers.arxiv_2307_05828.minMaximizerCard_eq_sub_of_mem_Ico`,
  `Papers.arxiv_2307_05828.minMaximizerCard_antitoneOn`,
  `Papers.arxiv_2307_05828.minMaximizerCard_le_sub_of_maximizerBreakpoint_le`: piecewise-constant
  maximizer cardinalities across breakpoint intervals and global antitonicity of `minMaximizerCard`.
* `Papers.arxiv_2307_05828.cardSliceMax_eq_at_maximizerBreakpoint`,
  `Papers.arxiv_2307_05828.maximizerBreakpoint_le_of_cardSliceMax_eq`,
  `Papers.arxiv_2307_05828.maximizerBreakpoint_pos`,
  `Papers.arxiv_2307_05828.inv_card_le_maximizerBreakpoint_one`,
  `Papers.arxiv_2307_05828.cardSliceMax_pred_strictMono_rho`,
  `Papers.arxiv_2307_05828.maximizerBreakpoint_one_unique`,
  `Papers.arxiv_2307_05828.maximizerBreakpoint_one_lt_one`,
  `Papers.arxiv_2307_05828.listPrivacyUpperBound_eq_of_le_maximizerBreakpoint_one`,
  `isLambdaMaximizer_topUnivSubset_of_le_maximizerBreakpoint_one`: adjacent-slice
  root equation, positivity, `1 / |Z|` lower bound, `< 1` upper bound, global root uniqueness for
  `j = 1`, and constant upper-bound regime on `[0, ρ_1]`.
* `Papers.arxiv_2307_05828.not_forall_isLambdaMaximizer_card_antitone_on_Ioo`,
  `Papers.arxiv_2307_05828.not_unique_cardSliceMax_eq_solution`: interior counterexamples on
  `Fin 5 → Fin 3`.

## Source correspondence

* `an-pn-IT2024.tex`:
  - Global antitonicity of maximizer cardinality (`\label{lem:list_priv_ub}`(iv),
    `\label{app:lemma-pf}`): `cardSliceMax_le_imp_of_le`, `cardSliceMax_le_succ_imp_of_le`,
    `minMaximizerCard_antitoneOn`.
  - Piecewise-constant cardinality regimes and breakpoint equations (`\label{lem:list_priv_ub}`(v),
    `\label{eq:lemma-2v}`, `\label{app:lemma-pf}`): `cardSliceMax_concave_nat`,
    `maximizerBreakpoint`, `maximizerBreakpoint_mem_Icc`, `maximizerBreakpoint_mono`,
    `cardSliceMax_eq_one_sub_listPrivacyUpperBound_of_mem_Icc`,
    `exists_isLambdaMaximizer_card_eq_sub_of_mem_Icc`, `minMaximizerCard_eq_sub_of_mem_Ico`,
    `minMaximizerCard_le_sub_of_maximizerBreakpoint_le`,
    `cardSliceMax_eq_at_maximizerBreakpoint`, `maximizerBreakpoint_le_of_cardSliceMax_eq`,
    `maximizerBreakpoint_pos`.
  - First breakpoint `0 < 1 / |Z| ≤ ρ_1 < 1` and low-`ρ` simplification (`\label{thm:achiev}`,
    `\label{eq:list_priv_proof}`): `inv_card_le_maximizerBreakpoint_one`,
    `cardSliceMax_pred_strictMono_rho`, `maximizerBreakpoint_one_unique`,
    `maximizerBreakpoint_one_lt_one`, `listPrivacyUpperBound_eq_of_le_maximizerBreakpoint_one`,
    `isLambdaMaximizer_topUnivSubset_of_le_maximizerBreakpoint_one`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05828

/-! ### Private fiber-increment and slice-tuple helpers -/

section PrivateBackbone

variable {X Z : Type*} [Fintype X]

private noncomputable def fiberTopProb (P_X : PMF X) (f : X → Z) (i : Z) (t : ℕ) : ℝ :=
  pmfSetProb P_X (topSubset P_X (fiberFinset f i) t)

private lemma fiberTopProb_zero (P_X : PMF X) (f : X → Z) (i : Z) :
    fiberTopProb P_X f i 0 = 0 := by simp [fiberTopProb]

private lemma fiberTopProb_mono {P_X : PMF X} {f : X → Z} {i : Z} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    fiberTopProb P_X f i t₁ ≤ fiberTopProb P_X f i t₂ :=
  pmfSetProb_mono (topSubset_mono h)

private lemma fiberTopProb_of_card_le {P_X : PMF X} {f : X → Z} {i : Z} {t : ℕ}
    (ht : (fiberFinset f i).card ≤ t) :
    fiberTopProb P_X f i t = pmfSetProb P_X (fiberFinset f i) := by
  rw [fiberTopProb, topSubset_of_card_le ht]

private lemma disjoint_topSubset_fiberFinset {P_X : PMF X} {f : X → Z} {i j : Z}
    (hij : i ≠ j) (s t : ℕ) :
    Disjoint (topSubset P_X (fiberFinset f i) s) (topSubset P_X (fiberFinset f j) t) :=
  (disjoint_fiberFinset hij).mono (topSubset_subset _ _ _) (topSubset_subset _ _ _)

private noncomputable def fiberTopDelta (P_X : PMF X) (f : X → Z) (i : Z) (t : ℕ) : ℝ :=
  fiberTopProb P_X f i (t + 1) - fiberTopProb P_X f i t

private lemma fiberTopDelta_antitone (P_X : PMF X) (f : X → Z) (i : Z) :
    Antitone (fiberTopDelta P_X f i) := by
  intro t₁ t₂ hle
  by_cases ht₂ : t₂ < (fiberFinset f i).card
  · have ht₁ : t₁ < (fiberFinset f i).card := lt_of_le_of_lt hle ht₂
    dsimp only [fiberTopDelta, fiberTopProb]
    rw [pmfSetProb_topSubset_succ ht₂, pmfSetProb_topSubset_succ ht₁, add_sub_cancel_left,
      add_sub_cancel_left]
    exact nthTopElem_antitone hle
  · have ht₂' : (fiberFinset f i).card ≤ t₂ := le_of_not_gt ht₂
    rw [fiberTopDelta, fiberTopProb_of_card_le (ht₂'.trans (Nat.le_succ t₂)),
      fiberTopProb_of_card_le ht₂', sub_self]
    exact sub_nonneg.mpr (fiberTopProb_mono (Nat.le_succ t₁))

private lemma fiberTopProb_step_le {P_X : PMF X} {f : X → Z} {i : Z} {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) :
    fiberTopProb P_X f i t₁ + fiberTopProb P_X f i t₂ ≤
      fiberTopProb P_X f i (t₁ + 1) + fiberTopProb P_X f i (t₂ - 1) := by
  have hant := fiberTopDelta_antitone P_X f i (by omega : t₁ ≤ t₂ - 1)
  dsimp only [fiberTopDelta] at hant
  rw [show t₂ - 1 + 1 = t₂ by omega] at hant; linarith

private lemma fiberTopProb_add_sub (P_X : PMF X) (f : X → Z) (i : Z) (a k : ℕ) :
    fiberTopProb P_X f i (a + k) - fiberTopProb P_X f i a =
      ∑ u ∈ Finset.range k, fiberTopDelta P_X f i (a + u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, show a + (k + 1) = (a + k) + 1 by omega]
    dsimp only [fiberTopDelta]; ring

private lemma fiberTopProb_add_le_balanced_of_le {P_X : PMF X} {f : X → Z} {i : Z}
    {t₁ t₂ s₁ s₂ : ℕ} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) (hs_diff : s₂ ≤ s₁ + 1)
    (hsum : t₁ + t₂ = s₁ + s₂) :
    fiberTopProb P_X f i t₁ + fiberTopProb P_X f i t₂ ≤
      fiberTopProb P_X f i s₁ + fiberTopProb P_X f i s₂ := by
  let k := s₁ - t₁
  have h1 := fiberTopProb_add_sub P_X f i t₁ k
  have h2 := fiberTopProb_add_sub P_X f i s₂ k
  rw [show t₁ + k = s₁ by omega] at h1
  rw [show s₂ + k = t₂ by omega] at h2
  have hle : ∑ u ∈ Finset.range k, fiberTopDelta P_X f i (s₂ + u) ≤
      ∑ u ∈ Finset.range k, fiberTopDelta P_X f i (t₁ + u) :=
    Finset.sum_le_sum fun u _ ↦ fiberTopDelta_antitone P_X f i (by omega)
  linarith

private lemma fiberTopProb_add_le_balanced {P_X : PMF X} {f : X → Z} {i : Z}
    {t₁ t₂ s₁ s₂ : ℕ} (hs₁ : s₁ ≤ s₂ + 1) (hs₂ : s₂ ≤ s₁ + 1) (hsum : t₁ + t₂ = s₁ + s₂) :
    fiberTopProb P_X f i t₁ + fiberTopProb P_X f i t₂ ≤
      fiberTopProb P_X f i s₁ + fiberTopProb P_X f i s₂ := by
  rcases le_total t₁ t₂ with ht | ht <;> rcases le_total s₁ s₂ with hs | hs
  · exact fiberTopProb_add_le_balanced_of_le ht hs hs₂ hsum
  · rw [add_comm (fiberTopProb P_X f i s₁)]
    exact fiberTopProb_add_le_balanced_of_le ht hs hs₁ (by omega)
  · rw [add_comm (fiberTopProb P_X f i t₁)]
    exact fiberTopProb_add_le_balanced_of_le ht hs hs₂ (by omega)
  · rw [add_comm (fiberTopProb P_X f i t₁), add_comm (fiberTopProb P_X f i s₁)]
    exact fiberTopProb_add_le_balanced_of_le ht hs hs₁ (by omega)

end PrivateBackbone

section PrivateTupleSlice

variable {X Z : Type*} [Fintype X] [Fintype Z]

private noncomputable def canonicalFiberUnion [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (a : Z → ℕ) : Finset X :=
  Finset.univ.biUnion (fun i ↦ topSubset P_X (fiberFinset f i) (a i))

private lemma card_canonicalFiberUnion [DecidableEq X] {P_X : PMF X} {f : X → Z} {a : Z → ℕ}
    (ha : ∀ i : Z, a i ≤ (fiberFinset f i).card) :
    (canonicalFiberUnion P_X f a).card = ∑ i : Z, a i := by
  rw [canonicalFiberUnion, Finset.card_biUnion (fun _ _ _ _ hij ↦
    disjoint_topSubset_fiberFinset hij _ _)]
  exact Finset.sum_congr rfl fun i _ ↦ card_topSubset_of_le (ha i)

private lemma upperBoundObj_canonicalFiberUnion [DecidableEq X] {P_X : PMF X} {f : X → Z}
    {l : ℕ} {ρ : ℝ} {a : Z → ℕ} (ha : ∀ i : Z, a i ≤ (fiberFinset f i).card) :
    upperBoundObj P_X f l ρ (canonicalFiberUnion P_X f a) =
      ∑ i : Z, ((1 - ρ) * fiberTopProb P_X f i (a i) +
        ρ * fiberTopProb P_X f i (a i + (l - ∑ j : Z, a j))) := by
  have hpmf : pmfSetProb P_X (canonicalFiberUnion P_X f a) =
      ∑ i : Z, fiberTopProb P_X f i (a i) := by
    rw [pmfSetProb_def, canonicalFiberUnion, Finset.sum_biUnion (fun _ _ _ _ hij ↦
      disjoint_topSubset_fiberFinset hij _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ (pmfSetProb_def P_X _).symm
  rw [upperBoundObj_eq, card_canonicalFiberUnion ha, hpmf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinter : canonicalFiberUnion P_X f a ∩ fiberFinset f i =
      topSubset P_X (fiberFinset f i) (a i) := by
    ext x
    simp only [canonicalFiberUnion, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_fiberFinset_iff]
    refine ⟨fun ⟨⟨j, hxj⟩, hfx⟩ ↦ ?_,
      fun hxi ↦ ⟨⟨i, hxi⟩, mem_fiberFinset_iff.mp (topSubset_subset P_X _ _ hxi)⟩⟩
    rwa [← hfx, mem_fiberFinset_iff.mp (topSubset_subset P_X _ _ hxj)]
  rw [← Finset.sdiff_inter_self_right, hinter]
  have hprob : fiberTopProb P_X f i (a i) +
      pmfSetProb P_X (topSubset P_X (fiberFinset f i \ topSubset P_X (fiberFinset f i) (a i))
        (l - ∑ j : Z, a j)) = fiberTopProb P_X f i (a i + (l - ∑ j : Z, a j)) := by
    dsimp only [fiberTopProb]
    rw [← pmfSetProb_union_disjoint (disjoint_topSubset_sdiff P_X _ _ _), union_topSubset_sdiff]
  rw [eq_sub_of_add_eq' hprob]; ring

private lemma sum_card_inter_fiberFinset [DecidableEq X] (f : X → Z) (Λ : Finset X) :
    ∑ i : Z, (Λ ∩ fiberFinset f i).card = Λ.card := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset Z), ∀ j ∈ (Finset.univ : Finset Z), i ≠ j →
      Disjoint (Λ ∩ fiberFinset f i) (Λ ∩ fiberFinset f j) :=
    fun _ _ _ _ hij ↦ (disjoint_fiberFinset hij).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have hbi : Finset.univ.biUnion (fun i ↦ Λ ∩ fiberFinset f i) = Λ := by ext x; simp
  rw [← Finset.card_biUnion hdisj, hbi]

private lemma upperBoundObj_le_canonicalFiberUnion_self [DecidableEq X] {P_X : PMF X} {f : X → Z}
    {l : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (Λ : Finset X) :
    upperBoundObj P_X f l ρ Λ ≤
      upperBoundObj P_X f l ρ
        (canonicalFiberUnion P_X f (fun i ↦ (Λ ∩ fiberFinset f i).card)) := by
  have ha : ∀ i : Z, (Λ ∩ fiberFinset f i).card ≤ (fiberFinset f i).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  have hpmf_Λ : pmfSetProb P_X Λ = ∑ i : Z, pmfSetProb P_X (Λ ∩ fiberFinset f i) := by
    have hbi : Finset.univ.biUnion (fun i ↦ Λ ∩ fiberFinset f i) = Λ := by ext x; simp
    nth_rw 1 [← hbi]; simp_rw [pmfSetProb_def]
    exact Finset.sum_biUnion fun _ _ _ _ hij ↦
      (disjoint_fiberFinset hij).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [upperBoundObj_eq, hpmf_Λ, Finset.mul_sum, ← Finset.sum_add_distrib,
    upperBoundObj_canonicalFiberUnion ha]
  simp_rw [sum_card_inter_fiberFinset f Λ]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdisj : Disjoint (Λ ∩ fiberFinset f i)
      (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) :=
    Finset.disjoint_left.mpr fun _ hxB hxC ↦
      (Finset.mem_sdiff.mp (topSubset_subset P_X _ _ hxC)).2 (Finset.mem_inter.mp hxB).1
  have hrew : pmfSetProb P_X (Λ ∩ fiberFinset f i) +
      ρ * pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) =
      (1 - ρ) * pmfSetProb P_X (Λ ∩ fiberFinset f i) +
        ρ * pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
          topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) := by
    rw [pmfSetProb_union_disjoint hdisj]; ring
  rw [hrew]
  have hB : pmfSetProb P_X (Λ ∩ fiberFinset f i) ≤
      fiberTopProb P_X f i (Λ ∩ fiberFinset f i).card :=
    pmfSetProb_le_topSubset (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩)
  have hmem_union : (Λ ∩ fiberFinset f i) ∪ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card) ∈
      (fiberFinset f i).powersetCard
        (min ((Λ ∩ fiberFinset f i).card + (l - Λ.card)) (fiberFinset f i).card) := by
    have hsdiff_card : (fiberFinset f i \ Λ).card =
        (fiberFinset f i).card - (Λ ∩ fiberFinset f i).card := by
      rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := Λ)),
        Finset.sdiff_inter_self_right]
    have hle_i := ha i
    refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset Finset.inter_subset_right
      ((topSubset_subset P_X _ _).trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, card_topSubset, hsdiff_card]; omega
  have hBC : pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
        topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) ≤
      fiberTopProb P_X f i ((Λ ∩ fiberFinset f i).card + (l - Λ.card)) := by
    have hle := pmfSetProb_le_topSubset (P_X := P_X) hmem_union
    rwa [topSubset_min_card] at hle
  exact add_le_add (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hρ₁))
    (mul_le_mul_of_nonneg_left hBC hρ₀)

private noncomputable def fiberCardTuples (f : X → Z) (m : ℕ) : Finset (Z → ℕ) := by
  classical
  exact (Fintype.piFinset (fun i : Z ↦ Finset.range ((fiberFinset f i).card + 1))).filter
    (fun a ↦ ∑ i : Z, a i = m)

private lemma mem_fiberCardTuples_iff {f : X → Z} {m : ℕ} {a : Z → ℕ} :
    a ∈ fiberCardTuples f m ↔
      (∀ i : Z, a i ≤ (fiberFinset f i).card) ∧ ∑ i : Z, a i = m := by
  classical
  simp only [fiberCardTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

private lemma fiberCardTuples_nonempty {f : X → Z} {m : ℕ} (hm : m ≤ Fintype.card X) :
    (fiberCardTuples f m).Nonempty := by
  classical
  obtain ⟨Λ, hΛ⟩ := Finset.powersetCard_nonempty.mpr (Finset.card_univ (α := X) ▸ hm)
  exact ⟨fun i ↦ (Λ ∩ fiberFinset f i).card, mem_fiberCardTuples_iff.mpr
    ⟨fun _ ↦ Finset.card_le_card Finset.inter_subset_right,
      (sum_card_inter_fiberFinset f Λ).trans (Finset.mem_powersetCard.mp hΛ).2⟩⟩

private noncomputable def tupleSliceObj (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) (m : ℕ)
    (a : Z → ℕ) : ℝ :=
  ∑ i : Z, ((1 - ρ) * fiberTopProb P_X f i (a i) + ρ * fiberTopProb P_X f i (a i + (l - m)))

private lemma cardSliceMax_eq_sup'_fiberCardTuples {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {m : ℕ} (hm : m ≤ Fintype.card X) :
    cardSliceMax P_X f l ρ m =
      (fiberCardTuples f m).sup' (fiberCardTuples_nonempty hm) (tupleSliceObj P_X f l ρ m) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [cardSliceMax_eq_sup' hm, Finset.sup'_le_iff]
    intro Λ hΛ
    have ha_sum : ∑ i : Z, (Λ ∩ fiberFinset f i).card = m :=
      (sum_card_inter_fiberFinset f Λ).trans (Finset.mem_powersetCard.mp hΛ).2
    have ha_le : ∀ i : Z, (Λ ∩ fiberFinset f i).card ≤ (fiberFinset f i).card :=
      fun _ ↦ Finset.card_le_card Finset.inter_subset_right
    have hobj := upperBoundObj_le_canonicalFiberUnion_self (P_X := P_X) (f := f) (l := l) hρ₀ hρ₁ Λ
    rw [upperBoundObj_canonicalFiberUnion ha_le, ha_sum] at hobj
    exact hobj.trans (Finset.le_sup' (tupleSliceObj P_X f l ρ m)
      (mem_fiberCardTuples_iff.mpr ⟨ha_le, ha_sum⟩))
  · rw [Finset.sup'_le_iff]
    intro a ha
    obtain ⟨ha_le, ha_sum⟩ := mem_fiberCardTuples_iff.mp ha
    have hobj := upperBoundObj_canonicalFiberUnion (P_X := P_X) (f := f) (l := l) (ρ := ρ) ha_le
    rw [ha_sum] at hobj
    exact hobj.symm.trans_le (upperBoundObj_le_cardSliceMax
      ((card_canonicalFiberUnion ha_le).trans ha_sum))

private lemma tupleSliceObj_affine_eq (P_X : PMF X) (f : X → Z) (l m : ℕ) (a : Z → ℕ) (ρ : ℝ) :
    tupleSliceObj P_X f l ρ m a =
      (∑ i : Z, fiberTopProb P_X f i (a i)) +
        ρ * ∑ i : Z, (fiberTopProb P_X f i (a i + (l - m)) - fiberTopProb P_X f i (a i)) := by
  rw [tupleSliceObj, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tupleSliceObj_le_add_sub_of_le {P_X : PMF X} {f : X → Z} {l m : ℕ} {a : Z → ℕ}
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    tupleSliceObj P_X f l r₂ m a ≤ tupleSliceObj P_X f l r₁ m a + (r₂ - r₁) := by
  rw [tupleSliceObj_affine_eq P_X f l m a r₂, tupleSliceObj_affine_eq P_X f l m a r₁]
  have hslope_le : ∑ i : Z, (fiberTopProb P_X f i (a i + (l - m)) - fiberTopProb P_X f i (a i)) ≤
      1 := by
    rw [← sum_pmfSetProb_fiberFinset P_X f]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : fiberTopProb P_X f i (a i + (l - m)) ≤ pmfSetProb P_X (fiberFinset f i) :=
      pmfSetProb_mono (topSubset_subset P_X _ _)
    have h2 : 0 ≤ fiberTopProb P_X f i (a i) := pmfSetProb_nonneg P_X _
    linarith
  nlinarith

private lemma cardSliceMax_mono_rho_of_le {P_X : PMF X} {f : X → Z} {l m : ℕ}
    (hm : m ≤ Fintype.card X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    cardSliceMax P_X f l r₁ m ≤ cardSliceMax P_X f l r₂ m := by
  classical
  rw [cardSliceMax_eq_sup' hm, cardSliceMax_eq_sup' hm, Finset.sup'_le_iff]
  intro Λ hΛ
  refine le_trans ?_ (Finset.le_sup' (upperBoundObj P_X f l r₂) hΛ)
  rw [upperBoundObj_eq, upperBoundObj_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hr
    (Finset.sum_nonneg fun _ _ ↦ pmfSetProb_nonneg P_X _)) _

private lemma cardSliceMax_le_add_sub_of_le {P_X : PMF X} {f : X → Z} {l m : ℕ}
    (hm : m ≤ Fintype.card X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    cardSliceMax P_X f l r₂ m ≤ cardSliceMax P_X f l r₁ m + (r₂ - r₁) := by
  classical
  rw [cardSliceMax_eq_sup' hm, Finset.sup'_le_iff]
  intro Λ hΛ
  have hle₁ : upperBoundObj P_X f l r₁ Λ ≤ cardSliceMax P_X f l r₁ m :=
    upperBoundObj_le_cardSliceMax (Finset.mem_powersetCard.mp hΛ).2
  have hslope : ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) ≤ 1 := by
    rw [← sum_pmfSetProb_fiberFinset P_X f]
    exact Finset.sum_le_sum fun i _ ↦
      pmfSetProb_mono ((topSubset_subset P_X _ _).trans Finset.sdiff_subset)
  rw [upperBoundObj_eq]; rw [upperBoundObj_eq] at hle₁; nlinarith

end PrivateTupleSlice

/-! ### Discrete concavity of `cardSliceMax` in slice cardinality -/

section DiscreteConcavity

variable {X Z : Type*} [Fintype X] [Fintype Z]

private lemma exists_balanced_fiberCardTuples {f : X → Z} {m : ℕ} {a b : Z → ℕ}
    (ha : a ∈ fiberCardTuples f m) (hb : b ∈ fiberCardTuples f (m + 2)) :
    ∃ c₁ ∈ fiberCardTuples f (m + 1), ∃ c₂ ∈ fiberCardTuples f (m + 1),
      ∀ i : Z, c₁ i + c₂ i = a i + b i ∧ c₁ i ≤ c₂ i + 1 ∧ c₂ i ≤ c₁ i + 1 := by
  classical
  obtain ⟨ha_le, ha_sum⟩ := mem_fiberCardTuples_iff.mp ha
  obtain ⟨hb_le, hb_sum⟩ := mem_fiberCardTuples_iff.mp hb
  let S : Finset Z := Finset.univ.filter (fun i : Z ↦ (a i + b i) % 2 = 1)
  let P : ℕ := ∑ i : Z, (a i + b i) / 2
  have hmod_eq : ∑ i : Z, (a i + b i) % 2 = S.card := by
    have hcongr : ∑ i : Z, (a i + b i) % 2 = ∑ i : Z, (if i ∈ S then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
    rw [hcongr, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hdiv_mod : 2 * P + S.card = 2 * m + 2 := by
    have hsum_tot : ∑ i : Z, (2 * ((a i + b i) / 2) + (a i + b i) % 2) =
        ∑ i : Z, (a i + b i) := Finset.sum_congr rfl fun i _ ↦ Nat.div_add_mod (a i + b i) 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmod_eq, Finset.sum_add_distrib,
      ha_sum, hb_sum] at hsum_tot
    dsimp only [P]; omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq (by omega : m + 1 - P ≤ S.card)
  let c₁ : Z → ℕ := fun i ↦ (a i + b i) / 2 + if i ∈ S₁ then 1 else 0
  let c₂ : Z → ℕ := fun i ↦ (a i + b i) / 2 + if i ∈ S \ S₁ then 1 else 0
  have hc₁_sum : ∑ i : Z, c₁ i = m + 1 := by
    dsimp only [c₁]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hS₁_card]
    dsimp only [P] at hdiv_mod ⊢; omega
  have hc₂_sum : ∑ i : Z, c₂ i = m + 1 := by
    dsimp only [c₂]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.card_sdiff_of_subset hS₁_sub, hS₁_card]
    dsimp only [P] at hdiv_mod ⊢; omega
  have hcoord : ∀ i : Z, c₁ i ≤ (fiberFinset f i).card ∧ c₂ i ≤ (fiberFinset f i).card ∧
      c₁ i + c₂ i = a i + b i ∧ c₁ i ≤ c₂ i + 1 ∧ c₂ i ≤ c₁ i + 1 := fun i ↦ by
    have hai := ha_le i; have hbi := hb_le i; have hsub : i ∈ S₁ → i ∈ S := @hS₁_sub i
    by_cases hiS₁ : i ∈ S₁ <;> by_cases hiS : i ∈ S
    · have hmod := (Finset.mem_filter.mp hiS).2
      have hns : i ∉ S \ S₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hiS₁
      dsimp only [c₁, c₂]; simp only [hiS₁, hns, ↓reduceIte]; omega
    · exact (hiS (hsub hiS₁)).elim
    · have hmod := (Finset.mem_filter.mp hiS).2
      have hs : i ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hiS, hiS₁⟩
      dsimp only [c₁, c₂]; simp only [hiS₁, hs, ↓reduceIte]; omega
    · have hmod : (a i + b i) % 2 ≠ 1 := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hiS
      have hns : i ∉ S \ S₁ := fun h ↦ hiS (Finset.mem_sdiff.mp h).1
      dsimp only [c₁, c₂]; simp only [hiS₁, hns, ↓reduceIte]; omega
  exact ⟨c₁, mem_fiberCardTuples_iff.mpr ⟨fun i ↦ (hcoord i).1, hc₁_sum⟩,
    c₂, mem_fiberCardTuples_iff.mpr ⟨fun i ↦ (hcoord i).2.1, hc₂_sum⟩, fun i ↦ (hcoord i).2.2⟩

/-- Discrete concavity of fixed-cardinality slice maxima: for `0 ≤ ρ ≤ 1` and
`m + 2 ≤ l ≤ Fintype.card X`, the sum of `cardSliceMax P_X f l ρ` at `m` and `m + 2` is at most
twice `cardSliceMax P_X f l ρ (m + 1)`. -/
theorem cardSliceMax_concave_nat {P_X : PMF X} {f : X → Z} {l m : ℕ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hm : m + 2 ≤ l) (hl : l ≤ Fintype.card X) :
    cardSliceMax P_X f l ρ m + cardSliceMax P_X f l ρ (m + 2) ≤
      2 * cardSliceMax P_X f l ρ (m + 1) := by
  have hm₀ : m ≤ Fintype.card X := by omega
  have hm₁ : m + 1 ≤ Fintype.card X := by omega
  have hm₂ : m + 2 ≤ Fintype.card X := hm.trans hl
  rw [cardSliceMax_eq_sup'_fiberCardTuples hρ₀ hρ₁ hm₀,
    cardSliceMax_eq_sup'_fiberCardTuples hρ₀ hρ₁ hm₂]
  obtain ⟨a, ha_mem, ha_eq⟩ :=
    Finset.exists_mem_eq_sup' (fiberCardTuples_nonempty hm₀) (tupleSliceObj P_X f l ρ m)
  obtain ⟨b, hb_mem, hb_eq⟩ :=
    Finset.exists_mem_eq_sup' (fiberCardTuples_nonempty hm₂) (tupleSliceObj P_X f l ρ (m + 2))
  rw [ha_eq, hb_eq]
  obtain ⟨c₁, hc₁_mem, c₂, hc₂_mem, hbal⟩ := exists_balanced_fiberCardTuples ha_mem hb_mem
  have hc₁_le : tupleSliceObj P_X f l ρ (m + 1) c₁ ≤ cardSliceMax P_X f l ρ (m + 1) := by
    rw [cardSliceMax_eq_sup'_fiberCardTuples hρ₀ hρ₁ hm₁]
    exact Finset.le_sup' (tupleSliceObj P_X f l ρ (m + 1)) hc₁_mem
  have hc₂_le : tupleSliceObj P_X f l ρ (m + 1) c₂ ≤ cardSliceMax P_X f l ρ (m + 1) := by
    rw [cardSliceMax_eq_sup'_fiberCardTuples hρ₀ hρ₁ hm₁]
    exact Finset.le_sup' (tupleSliceObj P_X f l ρ (m + 1)) hc₂_mem
  suffices hsum : tupleSliceObj P_X f l ρ m a + tupleSliceObj P_X f l ρ (m + 2) b ≤
      tupleSliceObj P_X f l ρ (m + 1) c₁ + tupleSliceObj P_X f l ρ (m + 1) c₂ by linarith
  dsimp only [tupleSliceObj]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hab_eq, hc₁₂, hc₂₁⟩ := hbal i
  have hu := fiberTopProb_add_le_balanced (P_X := P_X) (f := f) (i := i) hc₁₂ hc₂₁ hab_eq.symm
  have hs := fiberTopProb_add_le_balanced (P_X := P_X) (f := f) (i := i)
    (t₁ := a i + (l - m)) (t₂ := b i + (l - (m + 2)))
    (s₁ := c₁ i + (l - (m + 1))) (s₂ := c₂ i + (l - (m + 1))) (by omega) (by omega) (by omega)
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hρ₁), mul_le_mul_of_nonneg_left hs hρ₀]

end DiscreteConcavity

/-! ### Symmetric tuple exchange and single-crossing of `cardSliceMax` in `ρ` -/

section SingleCrossing

variable {X Z : Type*} [Fintype X] [Fintype Z]

private lemma sum_nat_update_univ [DecidableEq Z] (g : Z → ℕ) (i : Z) (v : ℕ) :
    (∑ j : Z, Function.update g i v j) + g i = (∑ j : Z, g j) + v := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update g i v) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  omega

private def tupleDist (a b : Z → ℕ) : ℕ := ∑ i : Z, ((a i - b i) + (b i - a i))

private lemma symmetric_tuple_exchange {P_X : PMF X} {f : X → Z} {l m₁ m₂ : ℕ}
    (hm₁₂ : m₁ < m₂) (hm₂ : m₂ ≤ l) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    {a b : Z → ℕ} (ha : a ∈ fiberCardTuples f m₁) (hb : b ∈ fiberCardTuples f m₂)
    {i₀ : Z} (hi₀ : a i₀ + (m₂ - m₁) < b i₀) :
    ∃ a' ∈ fiberCardTuples f m₁, ∃ b' ∈ fiberCardTuples f m₂,
      tupleSliceObj P_X f l r m₁ a + tupleSliceObj P_X f l r m₂ b ≤
        tupleSliceObj P_X f l r m₁ a' + tupleSliceObj P_X f l r m₂ b' ∧
      tupleDist a' b' < tupleDist a b := by
  classical
  obtain ⟨ha_le, ha_sum⟩ := mem_fiberCardTuples_iff.mp ha
  obtain ⟨hb_le, hb_sum⟩ := mem_fiberCardTuples_iff.mp hb
  have hex_i₁ : ∃ i₁ : Z, i₁ ≠ i₀ ∧ b i₁ < a i₁ := by
    by_contra hall; push Not at hall
    have herase_le : ∑ i ∈ Finset.univ.erase i₀, a i ≤ ∑ i ∈ Finset.univ.erase i₀, b i :=
      Finset.sum_le_sum fun i hi ↦ hall i (Finset.ne_of_mem_erase hi)
    have ha_sp := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)).symm
    have hb_sp := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ i₀)).symm
    omega
  obtain ⟨i₁, hi₁₀, hba₁⟩ := hex_i₁
  let a' : Z → ℕ := Function.update (Function.update a i₁ (a i₁ - 1)) i₀ (a i₀ + 1)
  let b' : Z → ℕ := Function.update (Function.update b i₁ (b i₁ + 1)) i₀ (b i₀ - 1)
  have ha'_i₀ : a' i₀ = a i₀ + 1 := Function.update_self _ _ _
  have hb'_i₀ : b' i₀ = b i₀ - 1 := Function.update_self _ _ _
  have ha'_i₁ : a' i₁ = a i₁ - 1 := by
    simp only [a', Function.update_of_ne hi₁₀, Function.update_self]
  have hb'_i₁ : b' i₁ = b i₁ + 1 := by
    simp only [b', Function.update_of_ne hi₁₀, Function.update_self]
  have ha'_ot : ∀ i, i ≠ i₀ → i ≠ i₁ → a' i = a i := fun i h₀ h₁ ↦ by
    simp only [a', Function.update_of_ne h₀, Function.update_of_ne h₁]
  have hb'_ot : ∀ i, i ≠ i₀ → i ≠ i₁ → b' i = b i := fun i h₀ h₁ ↦ by
    simp only [b', Function.update_of_ne h₀, Function.update_of_ne h₁]
  have ha'_mem : a' ∈ fiberCardTuples f m₁ := by
    refine mem_fiberCardTuples_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · by_cases h₀ : i = i₀
      · subst h₀; rw [ha'_i₀]; have := hb_le i; omega
      · by_cases h₁ : i = i₁
        · subst h₁; rw [ha'_i₁]; exact (Nat.sub_le _ _).trans (ha_le _)
        · rw [ha'_ot i h₀ h₁]; exact ha_le i
    · have h1 := sum_nat_update_univ (Function.update a i₁ (a i₁ - 1)) i₀ (a i₀ + 1)
      have h2 := sum_nat_update_univ a i₁ (a i₁ - 1)
      rw [Function.update_of_ne hi₁₀.symm] at h1; dsimp only [a']; omega
  have hb'_mem : b' ∈ fiberCardTuples f m₂ := by
    refine mem_fiberCardTuples_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · by_cases h₀ : i = i₀
      · subst h₀; rw [hb'_i₀]; exact (Nat.sub_le _ _).trans (hb_le _)
      · by_cases h₁ : i = i₁
        · subst h₁; rw [hb'_i₁]; have := ha_le i; omega
        · rw [hb'_ot i h₀ h₁]; exact hb_le i
    · have h1 := sum_nat_update_univ (Function.update b i₁ (b i₁ + 1)) i₀ (b i₀ - 1)
      have h2 := sum_nat_update_univ b i₁ (b i₁ + 1)
      rw [Function.update_of_ne hi₁₀.symm] at h1; dsimp only [b']; omega
  refine ⟨a', ha'_mem, b', hb'_mem, ?_, ?_⟩
  · dsimp only [tupleSliceObj]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h₀ : i = i₀
    · subst h₀; rw [ha'_i₀, hb'_i₀]
      have hu := fiberTopProb_step_le (P_X := P_X) (f := f) (i := i) (by omega : a i < b i)
      have hs := fiberTopProb_step_le (P_X := P_X) (f := f) (i := i)
        (by omega : a i + (l - m₁) < b i + (l - m₂))
      rw [show a i + (l - m₁) + 1 = a i + 1 + (l - m₁) by omega,
        show b i + (l - m₂) - 1 = b i - 1 + (l - m₂) by omega] at hs
      linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr₁), mul_le_mul_of_nonneg_left hs hr₀]
    · by_cases h₁ : i = i₁
      · subst h₁; rw [ha'_i₁, hb'_i₁]
        have hu := fiberTopProb_step_le (P_X := P_X) (f := f) (i := i) hba₁
        have hs := fiberTopProb_step_le (P_X := P_X) (f := f) (i := i)
          (by omega : b i + (l - m₂) < a i + (l - m₁))
        rw [show b i + (l - m₂) + 1 = b i + 1 + (l - m₂) by omega,
          show a i + (l - m₁) - 1 = a i - 1 + (l - m₁) by omega] at hs
        linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr₁),
          mul_le_mul_of_nonneg_left hs hr₀]
      · rw [ha'_ot i h₀ h₁, hb'_ot i h₀ h₁]
  · let g : Z → ℕ := fun i ↦ (a i - b i) + (b i - a i)
    let g' : Z → ℕ := fun i ↦ (a' i - b' i) + (b' i - a' i)
    have hsp_g : ∑ i : Z, g i = g i₀ + (g i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g i) := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) g
          (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩)]
    have hsp_g' : ∑ i : Z, g' i =
        g' i₀ + (g' i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g' i) := by
      rw [← Finset.add_sum_erase Finset.univ g' (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) g'
          (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g' i =
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g i := Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [g', g]
      rw [ha'_ot i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1,
        hb'_ot i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
    have hg₀ : g' i₀ < g i₀ := by dsimp only [g', g]; rw [ha'_i₀, hb'_i₀]; omega
    have hg₁ : g' i₁ ≤ g i₁ := by dsimp only [g', g]; rw [ha'_i₁, hb'_i₁]; omega
    change ∑ i : Z, g' i < ∑ i : Z, g i; omega

private lemma exists_right_opt_stability_radius (P_X : PMF X) (f : X → Z) (l : ℕ)
    {m : ℕ} (hm : m ≤ Fintype.card X) {ρs : ℝ} (hρs₀ : 0 ≤ ρs) (hρs₁ : ρs ≤ 1) :
    ∃ δ > 0, ∀ r : ℝ, ρs ≤ r → r - ρs < δ →
      ∀ a ∈ fiberCardTuples f m,
        tupleSliceObj P_X f l r m a = cardSliceMax P_X f l r m →
        tupleSliceObj P_X f l ρs m a = cardSliceMax P_X f l ρs m := by
  classical
  let sub := (fiberCardTuples f m).filter
    (fun a ↦ tupleSliceObj P_X f l ρs m a < cardSliceMax P_X f l ρs m)
  by_cases hsub : sub.Nonempty
  · let δ := cardSliceMax P_X f l ρs m - sub.sup' hsub (tupleSliceObj P_X f l ρs m)
    have hδ_pos : 0 < δ := sub_pos.mpr
      ((Finset.sup'_lt_iff hsub).mpr fun a ha ↦ (Finset.mem_filter.mp ha).2)
    refine ⟨δ, hδ_pos, fun r hr₀ hr_lt a ha hopt_r ↦ ?_⟩
    have hle_s : tupleSliceObj P_X f l ρs m a ≤ cardSliceMax P_X f l ρs m := by
      rw [cardSliceMax_eq_sup'_fiberCardTuples hρs₀ hρs₁ hm]
      exact Finset.le_sup' (tupleSliceObj P_X f l ρs m) ha
    by_contra hne
    have ha_sub : a ∈ sub := Finset.mem_filter.mpr ⟨ha, lt_of_le_of_ne hle_s hne⟩
    have hle_sup := Finset.le_sup' (tupleSliceObj P_X f l ρs m) ha_sub
    have hlip := tupleSliceObj_le_add_sub_of_le (P_X := P_X) (f := f) (l := l) (m := m) (a := a) hr₀
    have hmono := cardSliceMax_mono_rho_of_le (P_X := P_X) (f := f) (l := l) hm hr₀
    dsimp only [δ] at hr_lt; linarith
  · refine ⟨1, zero_lt_one, fun _ _ _ a ha _ ↦ ?_⟩
    by_contra hne
    have hle_s : tupleSliceObj P_X f l ρs m a ≤ cardSliceMax P_X f l ρs m := by
      rw [cardSliceMax_eq_sup'_fiberCardTuples hρs₀ hρs₁ hm]
      exact Finset.le_sup' (tupleSliceObj P_X f l ρs m) ha
    exact hsub ⟨a, Finset.mem_filter.mpr ⟨ha, lt_of_le_of_ne hle_s hne⟩⟩

private lemma exists_last_crossing {P_X : PMF X} {f : X → Z} {l m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ Fintype.card X) (hm₂ : m₂ ≤ Fintype.card X) {ρ₁ ρ₂ : ℝ} (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hle : cardSliceMax P_X f l ρ₁ m₂ ≤ cardSliceMax P_X f l ρ₁ m₁)
    (hgt : cardSliceMax P_X f l ρ₂ m₁ < cardSliceMax P_X f l ρ₂ m₂) :
    ∃ ρs ∈ Set.Ico ρ₁ ρ₂,
      cardSliceMax P_X f l ρs m₂ = cardSliceMax P_X f l ρs m₁ ∧
      ∀ r ∈ Set.Ioc ρs ρ₂, cardSliceMax P_X f l r m₁ < cardSliceMax P_X f l r m₂ := by
  let S : Set ℝ := {r ∈ Set.Icc ρ₁ ρ₂ | cardSliceMax P_X f l r m₂ ≤ cardSliceMax P_X f l r m₁}
  have hS_ne : S.Nonempty := ⟨ρ₁, ⟨le_rfl, hρ₁₂⟩, hle⟩
  have hS_bdd : BddAbove S := ⟨ρ₂, fun _ hr ↦ hr.1.2⟩
  let ρs : ℝ := sSup S
  have hρ₁_le_s : ρ₁ ≤ ρs := le_csSup hS_bdd ⟨⟨le_rfl, hρ₁₂⟩, hle⟩
  have hρs_le_ρ₂ : ρs ≤ ρ₂ := csSup_le hS_ne fun _ hr ↦ hr.1.2
  have hle_at_s : cardSliceMax P_X f l ρs m₂ ≤ cardSliceMax P_X f l ρs m₁ := by
    by_contra hgt_s; push Not at hgt_s
    let ε := cardSliceMax P_X f l ρs m₂ - cardSliceMax P_X f l ρs m₁
    have hε : 0 < ε := sub_pos.mpr hgt_s
    have hub : ∀ x ∈ S, x ≤ ρs - ε := fun x hx ↦ by
      have hx_le : x ≤ ρs := le_csSup hS_bdd hx
      have hmono := cardSliceMax_mono_rho_of_le (P_X := P_X) (f := f) (l := l) hm₁ hx_le
      have hlip := cardSliceMax_le_add_sub_of_le (P_X := P_X) (f := f) (l := l) hm₂ hx_le
      dsimp only [ε]; linarith [hx.2]
    linarith [csSup_le hS_ne hub]
  have hρs_lt_ρ₂ : ρs < ρ₂ := lt_of_le_of_ne hρs_le_ρ₂ fun heq ↦
    not_lt_of_ge (heq ▸ hle_at_s) hgt
  have hall_gt : ∀ r ∈ Set.Ioc ρs ρ₂, cardSliceMax P_X f l r m₁ < cardSliceMax P_X f l r m₂ := by
    intro r hr; by_contra hle_r; push Not at hle_r
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hρ₁_le_s.trans hr.1.le, hr.2⟩, hle_r⟩) hr.1
  refine ⟨ρs, ⟨hρ₁_le_s, hρs_lt_ρ₂⟩, le_antisymm hle_at_s ?_, hall_gt⟩
  by_contra hlt_s; push Not at hlt_s
  let ε := cardSliceMax P_X f l ρs m₁ - cardSliceMax P_X f l ρs m₂
  let r := min ρ₂ (ρs + ε / 2)
  have hρs_lt_r : ρs < r := lt_min hρs_lt_ρ₂ (by linarith [sub_pos.mpr hlt_s])
  have hr_sub : r - ρs ≤ ε / 2 := by linarith [min_le_right ρ₂ (ρs + ε / 2)]
  have hmono := cardSliceMax_mono_rho_of_le (P_X := P_X) (f := f) (l := l) hm₁ hρs_lt_r.le
  have hlip := cardSliceMax_le_add_sub_of_le (P_X := P_X) (f := f) (l := l) hm₂ hρs_lt_r.le
  have hgt_r := hall_gt r ⟨hρs_lt_r, min_le_left _ _⟩
  dsimp only [ε] at hr_sub; linarith

/-- General single-crossing of fixed-cardinality slice maxima in `ρ ∈ [0, 1]`: for
`0 ≤ ρ₁ ≤ ρ₂ ≤ 1` and `m₁ ≤ m₂ ≤ l ≤ Fintype.card X`, if `cardSliceMax P_X f l ρ₁ m₂ ≤
cardSliceMax P_X f l ρ₁ m₁`, then `cardSliceMax P_X f l ρ₂ m₂ ≤ cardSliceMax P_X f l ρ₂ m₁`. -/
theorem cardSliceMax_le_imp_of_le {P_X : PMF X} {f : X → Z} {l m₁ m₂ : ℕ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ l) (hl : l ≤ Fintype.card X)
    (hle : cardSliceMax P_X f l ρ₁ m₂ ≤ cardSliceMax P_X f l ρ₁ m₁) :
    cardSliceMax P_X f l ρ₂ m₂ ≤ cardSliceMax P_X f l ρ₂ m₁ := by
  classical
  rcases eq_or_lt_of_le hm₁₂ with rfl | hlt_m
  · exact le_rfl
  by_contra hgt; push Not at hgt
  have hm₂_card : m₂ ≤ Fintype.card X := hm₂.trans hl
  have hm₁_card : m₁ ≤ Fintype.card X := hlt_m.le.trans hm₂_card
  have hρ₂_lt_one : ρ₂ < 1 := lt_of_le_of_ne hρ₂ fun heq ↦
    not_lt_of_ge (heq ▸ cardSliceMax_one_rho_antitone hl hlt_m.le hm₂) hgt
  obtain ⟨ρs, ⟨hρ₁_le_s, hρs_lt_ρ₂⟩, heq_at_s, hall_gt⟩ :=
    exists_last_crossing hm₁_card hm₂_card hρ₁₂ hle hgt
  have hρs₀ : 0 ≤ ρs := hρ₁.trans hρ₁_le_s
  have hρs_lt_one : ρs < 1 := hρs_lt_ρ₂.trans hρ₂_lt_one
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    exists_right_opt_stability_radius P_X f l hm₁_card hρs₀ hρs_lt_one.le
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    exists_right_opt_stability_radius P_X f l hm₂_card hρs₀ hρs_lt_one.le
  let r := min ρ₂ (ρs + min δ₁ δ₂ / 2)
  have hρs_lt_r : ρs < r := lt_min hρs_lt_ρ₂ (by linarith [lt_min hδ₁_pos hδ₂_pos])
  have hr₀ : 0 ≤ r := hρs₀.trans hρs_lt_r.le
  have hr_lt_one : r < 1 := (min_le_left _ _).trans_lt hρ₂_lt_one
  have hr_δ₁ : r - ρs < δ₁ := by
    linarith [min_le_right ρ₂ (ρs + min δ₁ δ₂ / 2), min_le_left δ₁ δ₂]
  have hr_δ₂ : r - ρs < δ₂ := by
    linarith [min_le_right ρ₂ (ρs + min δ₁ δ₂ / 2), min_le_right δ₁ δ₂]
  let opt := fun m : ℕ ↦ (fiberCardTuples f m).filter
    (fun a ↦ tupleSliceObj P_X f l r m a = cardSliceMax P_X f l r m)
  have hopt_ne : ∀ {m : ℕ} (hm : m ≤ Fintype.card X), (opt m).Nonempty := fun {m} hm ↦ by
    obtain ⟨a, ha_m, ha_e⟩ :=
      Finset.exists_mem_eq_sup' (fiberCardTuples_nonempty hm) (tupleSliceObj P_X f l r m)
    rw [← cardSliceMax_eq_sup'_fiberCardTuples hr₀ hr_lt_one.le hm] at ha_e
    exact ⟨a, Finset.mem_filter.mpr ⟨ha_m, ha_e.symm⟩⟩
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image (opt m₁ ×ˢ opt m₂)
    (fun q ↦ tupleDist q.1 q.2) ((hopt_ne hm₁_card).product (hopt_ne hm₂_card))
  obtain ⟨ha_mem, ha_r⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp_mem).1
  obtain ⟨hb_mem, hb_r⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp_mem).2
  have hbound_ab : ∀ i : Z, p.2 i ≤ p.1 i + (m₂ - m₁) := fun i₀ ↦ by
    by_contra hlt_i₀; push Not at hlt_i₀
    obtain ⟨a', ha'_m, b', hb'_m, hobj_le, hdist_lt⟩ :=
      symmetric_tuple_exchange (P_X := P_X) hlt_m hm₂ hr₀ hr_lt_one.le ha_mem hb_mem hlt_i₀
    have ha'_le : tupleSliceObj P_X f l r m₁ a' ≤ cardSliceMax P_X f l r m₁ := by
      rw [cardSliceMax_eq_sup'_fiberCardTuples hr₀ hr_lt_one.le hm₁_card]
      exact Finset.le_sup' (tupleSliceObj P_X f l r m₁) ha'_m
    have hb'_le : tupleSliceObj P_X f l r m₂ b' ≤ cardSliceMax P_X f l r m₂ := by
      rw [cardSliceMax_eq_sup'_fiberCardTuples hr₀ hr_lt_one.le hm₂_card]
      exact Finset.le_sup' (tupleSliceObj P_X f l r m₂) hb'_m
    exact not_lt_of_ge (hp_min (a', b') (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨ha'_m, by linarith⟩, Finset.mem_filter.mpr ⟨hb'_m, by linarith⟩⟩))
      hdist_lt
  have h_at_one : tupleSliceObj P_X f l 1 m₂ p.2 ≤ tupleSliceObj P_X f l 1 m₁ p.1 := by
    dsimp only [tupleSliceObj]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [sub_self, zero_mul, zero_add, one_mul]
    have hi := hbound_ab i; exact fiberTopProb_mono (by omega)
  have ha_s := hδ₁ r hρs_lt_r.le hr_δ₁ p.1 ha_mem ha_r
  have hb_s := hδ₂ r hρs_lt_r.le hr_δ₂ p.2 hb_mem hb_r
  let θ := (r - ρs) / (1 - ρs)
  have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hρs_lt_r) (sub_pos.mpr hρs_lt_one)
  have h1_θ : 0 < 1 - θ := by
    have : 1 - θ = (1 - r) / (1 - ρs) := by
      dsimp only [θ]; field_simp [ne_of_gt (sub_pos.mpr hρs_lt_one)]; ring
    rw [this]; exact div_pos (sub_pos.mpr hr_lt_one) (sub_pos.mpr hρs_lt_one)
  have hconv : ∀ (m : ℕ) (c : Z → ℕ), tupleSliceObj P_X f l r m c =
      (1 - θ) * tupleSliceObj P_X f l ρs m c + θ * tupleSliceObj P_X f l 1 m c := fun m c ↦ by
    have hr_eq : r = (1 - θ) * ρs + θ * 1 := by
      dsimp only [θ]; field_simp [ne_of_gt (sub_pos.mpr hρs_lt_one)]; ring
    rw [tupleSliceObj_affine_eq P_X f l m c r, tupleSliceObj_affine_eq P_X f l m c ρs,
      tupleSliceObj_affine_eq P_X f l m c 1, hr_eq]; ring
  have hgt_r := hall_gt r ⟨hρs_lt_r, min_le_left _ _⟩
  rw [← hb_r, ← ha_r, hconv m₂ p.2, hconv m₁ p.1, hb_s, ha_s, heq_at_s] at hgt_r
  nlinarith

/-- Adjacent single-crossing of `cardSliceMax` in `ρ ∈ [0, 1]`: for `0 ≤ ρ₁ ≤ ρ₂ ≤ 1` and
`m + 1 ≤ l ≤ Fintype.card X`, if `cardSliceMax P_X f l ρ₁ (m + 1) ≤ cardSliceMax P_X f l ρ₁ m`,
then `cardSliceMax P_X f l ρ₂ (m + 1) ≤ cardSliceMax P_X f l ρ₂ m`. -/
theorem cardSliceMax_le_succ_imp_of_le {P_X : PMF X} {f : X → Z} {l m : ℕ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) (hm : m + 1 ≤ l) (hl : l ≤ Fintype.card X)
    (hle : cardSliceMax P_X f l ρ₁ (m + 1) ≤ cardSliceMax P_X f l ρ₁ m) :
    cardSliceMax P_X f l ρ₂ (m + 1) ≤ cardSliceMax P_X f l ρ₂ m :=
  cardSliceMax_le_imp_of_le hρ₁ hρ₁₂ hρ₂ (Nat.le_succ m) hm hl hle

end SingleCrossing

/-! ### Canonical breakpoints, global cardinality antitonicity, and properties of `ρ_1` -/

section BreakpointsAndMonotonicity

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Canonical breakpoint `ρ_j ∈ [0, 1]` for the `j`-th cardinality transition from `l - j + 1` to
`l - j` in the list-privacy upper bound: `0` at `j = 0`, the least `ρ ∈ [0, 1]` satisfying
`cardSliceMax P_X f l ρ (l - j + 1) ≤ cardSliceMax P_X f l ρ (l - j)` for `1 ≤ j ≤ l`, and `1` for
`l < j`. -/
noncomputable def maximizerBreakpoint (P_X : PMF X) (f : X → Z) (l j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j ≤ l then
    sInf {ρ ∈ Set.Icc (0 : ℝ) 1 |
      cardSliceMax P_X f l ρ (l - j + 1) ≤ cardSliceMax P_X f l ρ (l - j)}
  else 1

theorem maximizerBreakpoint_def (P_X : PMF X) (f : X → Z) (l j : ℕ) :
    maximizerBreakpoint P_X f l j =
      if j = 0 then 0
      else if j ≤ l then
        sInf {ρ ∈ Set.Icc (0 : ℝ) 1 |
          cardSliceMax P_X f l ρ (l - j + 1) ≤ cardSliceMax P_X f l ρ (l - j)}
      else 1 := by rfl

@[simp, grind =] theorem maximizerBreakpoint_zero (P_X : PMF X) (f : X → Z) (l : ℕ) :
    maximizerBreakpoint P_X f l 0 = 0 := by simp [maximizerBreakpoint]

/-- For `l < j`, `maximizerBreakpoint P_X f l j` equals `1`. -/
theorem maximizerBreakpoint_of_gt (P_X : PMF X) (f : X → Z) {l j : ℕ} (hj : l < j) :
    maximizerBreakpoint P_X f l j = 1 := by
  simp [maximizerBreakpoint, show j ≠ 0 by omega, show ¬ (j ≤ l) by omega]

@[simp, grind =] theorem maximizerBreakpoint_succ_self (P_X : PMF X) (f : X → Z) (l : ℕ) :
    maximizerBreakpoint P_X f l (l + 1) = 1 :=
  maximizerBreakpoint_of_gt P_X f (Nat.lt_succ_self l)

private def breakpointSet (P_X : PMF X) (f : X → Z) (l j : ℕ) : Set ℝ :=
  {ρ ∈ Set.Icc (0 : ℝ) 1 | cardSliceMax P_X f l ρ (l - j + 1) ≤ cardSliceMax P_X f l ρ (l - j)}

private lemma maximizerBreakpoint_of_pos_of_le {P_X : PMF X} {f : X → Z} {l j : ℕ}
    (hj₁ : 1 ≤ j) (hjl : j ≤ l) :
    maximizerBreakpoint P_X f l j = sInf (breakpointSet P_X f l j) := by
  simp [maximizerBreakpoint, breakpointSet, show j ≠ 0 by omega, hjl]

private lemma breakpointSet_bddBelow (P_X : PMF X) (f : X → Z) (l j : ℕ) :
    BddBelow (breakpointSet P_X f l j) := ⟨0, fun _ hρ ↦ hρ.1.1⟩

private lemma one_mem_breakpointSet {P_X : PMF X} {f : X → Z} {l j : ℕ}
    (hj₁ : 1 ≤ j) (hjl : j ≤ l) (hl : l ≤ Fintype.card X) :
    (1 : ℝ) ∈ breakpointSet P_X f l j :=
  ⟨⟨zero_le_one, le_rfl⟩, cardSliceMax_one_rho_antitone hl (Nat.le_succ (l - j)) (by omega)⟩

/-- For `l ≤ Fintype.card X` and every `j : ℕ`, `maximizerBreakpoint P_X f l j` lies in
`Set.Icc 0 1`. -/
theorem maximizerBreakpoint_mem_Icc {P_X : PMF X} {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) (j : ℕ) :
    maximizerBreakpoint P_X f l j ∈ Set.Icc 0 1 := by
  by_cases hj₀ : j = 0
  · subst hj₀; simp
  · by_cases hjl : j ≤ l
    · have hj₁ : 1 ≤ j := by omega
      rw [maximizerBreakpoint_of_pos_of_le hj₁ hjl]
      have h1 := one_mem_breakpointSet (P_X := P_X) (f := f) hj₁ hjl hl
      exact ⟨le_csInf ⟨1, h1⟩ fun _ hρ ↦ hρ.1.1, csInf_le (breakpointSet_bddBelow P_X f l j) h1⟩
    · rw [maximizerBreakpoint_of_gt P_X f (by omega)]; exact ⟨zero_le_one, le_rfl⟩

/-- For `l ≤ Fintype.card X`, the sequence `j ↦ maximizerBreakpoint P_X f l j` is monotone. -/
theorem maximizerBreakpoint_mono {P_X : PMF X} {f : X → Z} {l : ℕ} (hl : l ≤ Fintype.card X) :
    Monotone (maximizerBreakpoint P_X f l) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  by_cases hj₀ : j = 0
  · subst hj₀; rw [maximizerBreakpoint_zero]; exact (maximizerBreakpoint_mem_Icc hl 1).1
  · by_cases hj1_le : j + 1 ≤ l
    · rw [maximizerBreakpoint_of_pos_of_le (by omega) (by omega),
        maximizerBreakpoint_of_pos_of_le (by omega) hj1_le]
      refine csInf_le_csInf (breakpointSet_bddBelow P_X f l j)
        ⟨1, one_mem_breakpointSet (by omega) hj1_le hl⟩ fun ρ hρ ↦ ⟨hρ.1, ?_⟩
      let m := l - (j + 1)
      have hm_conc := cardSliceMax_concave_nat (P_X := P_X) (f := f) (l := l) (m := m)
        hρ.1.1 hρ.1.2 (by omega) hl
      have hρ_le : cardSliceMax P_X f l ρ (m + 1) ≤ cardSliceMax P_X f l ρ m := hρ.2
      have hstep : cardSliceMax P_X f l ρ (m + 2) ≤ cardSliceMax P_X f l ρ (m + 1) := by linarith
      simpa only [show m + 2 = l - j + 1 by omega, show m + 1 = l - j by omega] using hstep
    · rw [maximizerBreakpoint_of_gt P_X f (by omega : l < j + 1)]
      exact (maximizerBreakpoint_mem_Icc hl j).2

private lemma cardSliceMax_le_at_maximizerBreakpoint {P_X : PMF X} {f : X → Z} {l j : ℕ}
    (hj₁ : 1 ≤ j) (hjl : j ≤ l) (hl : l ≤ Fintype.card X) :
    cardSliceMax P_X f l (maximizerBreakpoint P_X f l j) (l - j + 1) ≤
      cardSliceMax P_X f l (maximizerBreakpoint P_X f l j) (l - j) := by
  let ρj := maximizerBreakpoint P_X f l j
  have hdef : ρj = sInf (breakpointSet P_X f l j) := maximizerBreakpoint_of_pos_of_le hj₁ hjl
  have hne : (breakpointSet P_X f l j).Nonempty := ⟨1, one_mem_breakpointSet hj₁ hjl hl⟩
  have hbdd := breakpointSet_bddBelow P_X f l j
  by_contra hgt; push Not at hgt
  let ε := cardSliceMax P_X f l ρj (l - j + 1) - cardSliceMax P_X f l ρj (l - j)
  have hε : 0 < ε := sub_pos.mpr hgt
  have hlb : ∀ r ∈ breakpointSet P_X f l j, ρj + ε ≤ r := fun r hr ↦ by
    have hρj_le : ρj ≤ r := by rw [hdef]; exact csInf_le hbdd hr
    have hmono := cardSliceMax_mono_rho_of_le (P_X := P_X) (f := f) (l := l)
      (m := l - j + 1) (by omega) hρj_le
    have hlip := cardSliceMax_le_add_sub_of_le (P_X := P_X) (f := f) (l := l)
      (m := l - j) (by omega) hρj_le
    dsimp only [ε]; linarith [hr.2]
  have hle_inf := le_csInf hne hlb
  rw [← hdef] at hle_inf; linarith

private lemma lt_cardSliceMax_of_lt_maximizerBreakpoint {P_X : PMF X} {f : X → Z} {l j : ℕ}
    {ρ : ℝ} (hj₁ : 1 ≤ j) (hjl : j ≤ l) (hρ : ρ ∈ Set.Icc 0 1)
    (hlt : ρ < maximizerBreakpoint P_X f l j) :
    cardSliceMax P_X f l ρ (l - j) < cardSliceMax P_X f l ρ (l - j + 1) := by
  rw [maximizerBreakpoint_of_pos_of_le hj₁ hjl] at hlt
  by_contra hge; push Not at hge
  exact not_lt_of_ge (csInf_le (breakpointSet_bddBelow P_X f l j) ⟨hρ, hge⟩) hlt

/-- Adjacent-slice root identity at `maximizerBreakpoint`: for `1 ≤ j ≤ l` and
`l ≤ Fintype.card X`, `cardSliceMax P_X f l (maximizerBreakpoint P_X f l j)` takes equal values at
`l - j + 1` and `l - j`. -/
theorem cardSliceMax_eq_at_maximizerBreakpoint {P_X : PMF X} {f : X → Z} {l j : ℕ}
    (hj₁ : 1 ≤ j) (hjl : j ≤ l) (hl : l ≤ Fintype.card X) :
    cardSliceMax P_X f l (maximizerBreakpoint P_X f l j) (l - j + 1) =
      cardSliceMax P_X f l (maximizerBreakpoint P_X f l j) (l - j) := by
  refine le_antisymm (cardSliceMax_le_at_maximizerBreakpoint hj₁ hjl hl) ?_
  have hmem := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl j
  rcases eq_or_lt_of_le hmem.1 with heq0 | hpos_j
  · rw [← heq0, cardSliceMax_zero_rho_eq (by omega), cardSliceMax_zero_rho_eq (by omega),
      topUnivSubset_def, topUnivSubset_def]
    exact pmfSetProb_mono (topSubset_mono (Nat.le_succ _))
  · let ρj := maximizerBreakpoint P_X f l j
    by_contra hgt; push Not at hgt
    let ε := cardSliceMax P_X f l ρj (l - j) - cardSliceMax P_X f l ρj (l - j + 1)
    let r := max 0 (ρj - ε / 2)
    have hr₀ : 0 ≤ r := le_max_left _ _
    have hr_lt : r < ρj := max_lt hpos_j (by linarith [sub_pos.mpr hgt])
    have hr_sub : ρj - r ≤ ε / 2 := by linarith [le_max_right (0 : ℝ) (ρj - ε / 2)]
    have hmono := cardSliceMax_mono_rho_of_le (P_X := P_X) (f := f) (l := l)
      (m := l - j + 1) (by omega) hr_lt.le
    have hlip := cardSliceMax_le_add_sub_of_le (P_X := P_X) (f := f) (l := l)
      (m := l - j) (by omega) hr_lt.le
    have hlt_r := lt_cardSliceMax_of_lt_maximizerBreakpoint (P_X := P_X) (f := f)
      hj₁ hjl ⟨hr₀, hr_lt.le.trans hmem.2⟩ hr_lt
    dsimp only [ε] at hr_sub; linarith

/-- Least-root property of `maximizerBreakpoint`: for `1 ≤ j ≤ l` and any `ρ ∈ Set.Icc 0 1` at
which `cardSliceMax P_X f l ρ (l - j + 1) = cardSliceMax P_X f l ρ (l - j)`, we have
`maximizerBreakpoint P_X f l j ≤ ρ`. -/
theorem maximizerBreakpoint_le_of_cardSliceMax_eq {P_X : PMF X} {f : X → Z} {l j : ℕ} {ρ : ℝ}
    (hj₁ : 1 ≤ j) (hjl : j ≤ l) (hρ : ρ ∈ Set.Icc 0 1)
    (heq : cardSliceMax P_X f l ρ (l - j + 1) = cardSliceMax P_X f l ρ (l - j)) :
    maximizerBreakpoint P_X f l j ≤ ρ := by
  rw [maximizerBreakpoint_of_pos_of_le hj₁ hjl]
  exact csInf_le (breakpointSet_bddBelow P_X f l j) ⟨hρ, heq.le⟩

private lemma exists_maximizer_card_iff_slice {P_X : PMF X} {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} {m : ℕ} (hm : m ≤ l) :
    (∃ Λ : Finset X, IsLambdaMaximizer P_X f l ρ Λ ∧ Λ.card = m) ↔
      cardSliceMax P_X f l ρ m = 1 - listPrivacyUpperBound P_X f l ρ := by
  refine ⟨fun ⟨Λ, hΛ, hcard⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rw [hΛ.listPrivacyUpperBound_eq, sub_sub_cancel]
    refine le_antisymm ?_ (upperBoundObj_le_cardSliceMax hcard)
    rw [cardSliceMax_eq_sup' (hm.trans hl), Finset.sup'_le_iff]
    exact fun Λ' hΛ' ↦ (isLambdaMaximizer_iff.mp hΛ).2 Λ'
      ((Finset.mem_powersetCard.mp hΛ').2.trans_le hm)
  · obtain ⟨Λ, hcard, hobj⟩ := exists_card_eq_achieves_cardSliceMax P_X f l ρ (hm.trans hl)
    refine ⟨Λ, isLambdaMaximizer_iff.mpr ⟨hcard.trans_le hm, fun Λ' hΛ' ↦ ?_⟩, hcard⟩
    rw [hobj, heq, one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax hl]
    exact (upperBoundObj_le_cardSliceMax rfl).trans
      (Finset.le_sup' (cardSliceMax P_X f l ρ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hΛ')))

private lemma cardSliceMax_le_of_mem_breakpoint_Icc {P_X : PMF X} {f : X → Z} {l j m : ℕ} {ρ : ℝ}
    (hj : j ≤ l) (hl : l ≤ Fintype.card X)
    (hρ : ρ ∈ Set.Icc (maximizerBreakpoint P_X f l j) (maximizerBreakpoint P_X f l (j + 1)))
    (hm : m ≤ l) :
    cardSliceMax P_X f l ρ m ≤ cardSliceMax P_X f l ρ (l - j) := by
  have hρ₀ : 0 ≤ ρ := (maximizerBreakpoint_mem_Icc hl j).1.trans hρ.1
  have hρ₁ : ρ ≤ 1 := hρ.2.trans (maximizerBreakpoint_mem_Icc hl (j + 1)).2
  rcases le_or_gt (l - j) m with hge | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ (ih (by omega) (by omega))
      let i := l - (l - j + k)
      have hi_le_j : i ≤ j := by omega
      have hsc := cardSliceMax_le_succ_imp_of_le (maximizerBreakpoint_mem_Icc hl i).1
        ((maximizerBreakpoint_mono hl hi_le_j).trans hρ.1) hρ₁ (by omega : l - i + 1 ≤ l) hl
        (cardSliceMax_le_at_maximizerBreakpoint (by omega) (hi_le_j.trans hj) hl)
      simpa only [show l - i = l - j + k by omega,
        show l - j + (k + 1) = l - j + k + 1 by omega] using hsc
  · have hstep_up : ∀ u : ℕ, u < l - j →
        cardSliceMax P_X f l ρ u ≤ cardSliceMax P_X f l ρ (u + 1) := fun u hu ↦ by
      let idx := l - u
      have hρ_le_idx : ρ ≤ maximizerBreakpoint P_X f l idx :=
        hρ.2.trans (maximizerBreakpoint_mono hl (by omega : j + 1 ≤ idx))
      rw [show u = l - idx by omega]
      rcases lt_or_eq_of_le hρ_le_idx with hlt_ρ | heq_ρ
      · exact (lt_cardSliceMax_of_lt_maximizerBreakpoint (by omega) (by omega)
          ⟨hρ₀, hρ₁⟩ hlt_ρ).le
      · rw [heq_ρ, cardSliceMax_eq_at_maximizerBreakpoint (by omega) (by omega) hl]
    have hchain : ∀ k u : ℕ, u + k = l - j →
        cardSliceMax P_X f l ρ u ≤ cardSliceMax P_X f l ρ (l - j) := by
      intro k
      induction k with
      | zero => intro u hu; rw [show u = l - j by omega]
      | succ k ih =>
        intro u hu
        exact (hstep_up u (by omega)).trans (ih (u + 1) (by omega))
    exact hchain (l - j - m) m (by omega)

/-- On each closed breakpoint interval `[maximizerBreakpoint P_X f l j,
maximizerBreakpoint P_X f l (j + 1)]` with `j ≤ l ≤ Fintype.card X`, the slice `l - j` attains
`1 - listPrivacyUpperBound P_X f l ρ`. -/
theorem cardSliceMax_eq_one_sub_listPrivacyUpperBound_of_mem_Icc {P_X : PMF X} {f : X → Z}
    {l j : ℕ} {ρ : ℝ} (hj : j ≤ l) (hl : l ≤ Fintype.card X)
    (hρ : ρ ∈ Set.Icc (maximizerBreakpoint P_X f l j) (maximizerBreakpoint P_X f l (j + 1))) :
    cardSliceMax P_X f l ρ (l - j) = 1 - listPrivacyUpperBound P_X f l ρ := by
  rw [one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax hl]
  refine le_antisymm
    (Finset.le_sup' (cardSliceMax P_X f l ρ) (Finset.mem_range.mpr (by omega))) ?_
  rw [Finset.sup'_le_iff]
  exact fun m hm ↦ cardSliceMax_le_of_mem_breakpoint_Icc hj hl hρ
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- On each closed breakpoint interval `[maximizerBreakpoint P_X f l j,
maximizerBreakpoint P_X f l (j + 1)]` with `j ≤ l ≤ Fintype.card X`, there exists a maximizer `Λ`
of `upperBoundObj P_X f l ρ` with cardinality `l - j`. -/
theorem exists_isLambdaMaximizer_card_eq_sub_of_mem_Icc {P_X : PMF X} {f : X → Z}
    {l j : ℕ} {ρ : ℝ} (hj : j ≤ l) (hl : l ≤ Fintype.card X)
    (hρ : ρ ∈ Set.Icc (maximizerBreakpoint P_X f l j) (maximizerBreakpoint P_X f l (j + 1))) :
    ∃ Λ : Finset X, IsLambdaMaximizer P_X f l ρ Λ ∧ Λ.card = l - j :=
  (exists_maximizer_card_iff_slice hl (Nat.sub_le l j)).mpr
    (cardSliceMax_eq_one_sub_listPrivacyUpperBound_of_mem_Icc hj hl hρ)

/-- On each half-open breakpoint interval `[maximizerBreakpoint P_X f l j,
maximizerBreakpoint P_X f l (j + 1))` with `j ≤ l ≤ Fintype.card X`, the minimum maximizer
cardinality `minMaximizerCard P_X f l ρ` equals `l - j`. -/
theorem minMaximizerCard_eq_sub_of_mem_Ico {P_X : PMF X} {f : X → Z}
    {l j : ℕ} {ρ : ℝ} (hj : j ≤ l) (hl : l ≤ Fintype.card X)
    (hρ : ρ ∈ Set.Ico (maximizerBreakpoint P_X f l j) (maximizerBreakpoint P_X f l (j + 1))) :
    minMaximizerCard P_X f l ρ = l - j := by
  obtain ⟨Λ₀, hΛ₀_max, hΛ₀_card⟩ :=
    exists_isLambdaMaximizer_card_eq_sub_of_mem_Icc (P_X := P_X) (f := f) hj hl ⟨hρ.1, hρ.2.le⟩
  refine le_antisymm (hΛ₀_card ▸ minMaximizerCard_le_card_of_isLambdaMaximizer hΛ₀_max) ?_
  obtain ⟨Λ, hcard_min, hΛ_max⟩ := exists_isLambdaMaximizer_card_eq_minMaximizerCard P_X f l ρ
  rw [← hcard_min]
  by_contra hlt; push Not at hlt
  have hρ₀ : 0 ≤ ρ := (maximizerBreakpoint_mem_Icc hl j).1.trans hρ.1
  have hρ₁ : ρ ≤ 1 := hρ.2.le.trans (maximizerBreakpoint_mem_Icc hl (j + 1)).2
  let idx := l - Λ.card
  have hstrict := lt_cardSliceMax_of_lt_maximizerBreakpoint (P_X := P_X) (f := f)
    (by omega) (by omega : idx ≤ l) ⟨hρ₀, hρ₁⟩
    (hρ.2.trans_le (maximizerBreakpoint_mono hl (by omega : j + 1 ≤ idx)))
  have h1 := (exists_maximizer_card_iff_slice hl (isLambdaMaximizer_iff.mp hΛ_max).1).mp
    ⟨Λ, hΛ_max, rfl⟩
  have h2 : cardSliceMax P_X f l ρ (l - idx + 1) ≤ 1 - listPrivacyUpperBound P_X f l ρ := by
    rw [one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax hl]
    exact Finset.le_sup' (cardSliceMax P_X f l ρ) (Finset.mem_range.mpr (by omega))
  rw [show l - idx = Λ.card by omega] at hstrict h2; linarith

/-- For `l ≤ Fintype.card X`, the minimum maximizer cardinality `minMaximizerCard P_X f l` is
antitone on `Set.Icc 0 1`. -/
theorem minMaximizerCard_antitoneOn {P_X : PMF X} {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) :
    AntitoneOn (minMaximizerCard P_X f l) (Set.Icc 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hρ₁₂
  let m₁ := minMaximizerCard P_X f l ρ₁
  obtain ⟨Λ₁, hΛ₁_card, hΛ₁_max⟩ := exists_isLambdaMaximizer_card_eq_minMaximizerCard P_X f l ρ₁
  have hm₁_le_l : m₁ ≤ l := by
    dsimp only [m₁]; rw [← hΛ₁_card]; exact (isLambdaMaximizer_iff.mp hΛ₁_max).1
  have hm₁_opt := (exists_maximizer_card_iff_slice hl hm₁_le_l).mp ⟨Λ₁, hΛ₁_max, hΛ₁_card⟩
  obtain ⟨m₂, hm₂_mem, hm₂_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_add_one (n := m₁)) (cardSliceMax P_X f l ρ₂)
  have hm₂_le_m₁ : m₂ ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂_mem)
  have hm₂_le_l : m₂ ≤ l := hm₂_le_m₁.trans hm₁_le_l
  have hm₂_global : cardSliceMax P_X f l ρ₂ m₂ = 1 - listPrivacyUpperBound P_X f l ρ₂ := by
    rw [one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax hl]
    refine le_antisymm
      (Finset.le_sup' (cardSliceMax P_X f l ρ₂)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm₂_le_l))) ?_
    rw [Finset.sup'_le_iff]
    intro m hm_range
    have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
    rcases le_or_gt m m₁ with hle_m₁ | hgt_m₁
    · rw [← hm₂_eq]
      exact Finset.le_sup' (cardSliceMax P_X f l ρ₂)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle_m₁))
    · have hdom : cardSliceMax P_X f l ρ₂ m ≤ cardSliceMax P_X f l ρ₂ m₁ := by
        refine cardSliceMax_le_imp_of_le hρ₁.1 hρ₁₂ hρ₂.2 hgt_m₁.le hml hl ?_
        rw [hm₁_opt, one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax hl]
        exact Finset.le_sup' (cardSliceMax P_X f l ρ₁)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hml))
      exact hdom.trans (hm₂_eq ▸ Finset.le_sup' (cardSliceMax P_X f l ρ₂)
        (Finset.mem_range.mpr (Nat.lt_succ_self m₁)))
  obtain ⟨Λ₂, hΛ₂_max, hΛ₂_card⟩ := (exists_maximizer_card_iff_slice hl hm₂_le_l).mpr hm₂_global
  exact (minMaximizerCard_le_card_of_isLambdaMaximizer hΛ₂_max).trans (hΛ₂_card.trans_le hm₂_le_m₁)

/-- For `j ≤ l ≤ Fintype.card X` and `maximizerBreakpoint P_X f l j ≤ ρ ≤ 1`, we have
`minMaximizerCard P_X f l ρ ≤ l - j`. -/
theorem minMaximizerCard_le_sub_of_maximizerBreakpoint_le {P_X : PMF X} {f : X → Z}
    {l j : ℕ} {ρ : ℝ} (hj : j ≤ l) (hl : l ≤ Fintype.card X)
    (hρ₀ : maximizerBreakpoint P_X f l j ≤ ρ) (hρ₁ : ρ ≤ 1) :
    minMaximizerCard P_X f l ρ ≤ l - j := by
  have hρj_mem := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl j
  obtain ⟨Λj, hΛj_max, hΛj_card⟩ :=
    exists_isLambdaMaximizer_card_eq_sub_of_mem_Icc (P_X := P_X) (f := f) hj hl
      ⟨le_rfl, maximizerBreakpoint_mono hl (Nat.le_succ j)⟩
  exact (minMaximizerCard_antitoneOn hl hρj_mem ⟨hρj_mem.1.trans hρ₀, hρ₁⟩ hρ₀).trans
    (hΛj_card ▸ minMaximizerCard_le_card_of_isLambdaMaximizer hΛj_max)

/-- When all point probabilities `(P_X x).toReal` are strictly positive, every breakpoint
`maximizerBreakpoint P_X f l j` with `1 ≤ j ≤ l ≤ Fintype.card X` is strictly positive. -/
theorem maximizerBreakpoint_pos {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal)
    {f : X → Z} {l j : ℕ} (hj₁ : 1 ≤ j) (hjl : j ≤ l) (hl : l ≤ Fintype.card X) :
    0 < maximizerBreakpoint P_X f l j := by
  refine lt_of_le_of_ne (maximizerBreakpoint_mem_Icc hl j).1 fun heq ↦ ?_
  have hat := cardSliceMax_eq_at_maximizerBreakpoint (P_X := P_X) (f := f) hj₁ hjl hl
  rw [← heq] at hat
  linarith [cardSliceMax_zero_rho_strictMono hpos (f := f) (l := l)
    (Nat.lt_succ_self (l - j)) (by omega : l - j + 1 ≤ Fintype.card X)]

/-- When `Z` is nonempty, all point probabilities `(P_X x).toReal` are strictly positive, and
`1 ≤ l ≤ Fintype.card X`, the first breakpoint `maximizerBreakpoint P_X f l 1` is at least
`1 / (Fintype.card Z : ℝ)`. -/
theorem inv_card_le_maximizerBreakpoint_one [Nonempty Z] {P_X : PMF X}
    (hpos : ∀ x, 0 < (P_X x).toReal) {f : X → Z} {l : ℕ}
    (hl₁ : 1 ≤ l) (hl : l ≤ Fintype.card X) :
    1 / (Fintype.card Z : ℝ) ≤ maximizerBreakpoint P_X f l 1 := by
  classical
  let ρ₁ := maximizerBreakpoint P_X f l 1
  have hρ₁_mem := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl 1
  by_contra hlt; push Not at hlt
  have hmul_lt : ρ₁ * (Fintype.card Z : ℝ) < 1 :=
    (lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hlt
  have hstrict_slice : cardSliceMax P_X f l ρ₁ (l - 1) < cardSliceMax P_X f l ρ₁ l := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset hl,
      cardSliceMax_eq_sup' (by omega : l - 1 ≤ Fintype.card X), Finset.sup'_lt_iff]
    intro Λ hΛ
    have hΛ_card : Λ.card = l - 1 := (Finset.mem_powersetCard.mp hΛ).2
    have hprob_lt : pmfSetProb P_X Λ < pmfSetProb P_X (topUnivSubset P_X l) := by
      have h1 : pmfSetProb P_X Λ ≤ cardSliceMax P_X f l 0 (l - 1) := by
        simpa only [upperBoundObj_zero_rho] using
          upperBoundObj_le_cardSliceMax (f := f) (l := l) (ρ := 0) hΛ_card
      have h2 := cardSliceMax_zero_rho_strictMono hpos (f := f) (l := l) (by omega : l - 1 < l) hl
      rw [cardSliceMax_zero_rho_eq hl] at h2
      exact h1.trans_lt h2
    have hfiber_bound : ∀ i : Z,
        pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) 1) ≤
          pmfSetProb P_X (topUnivSubset P_X l) - pmfSetProb P_X Λ := fun i ↦ by
      let C := Λ ∪ topSubset P_X (fiberFinset f i \ Λ) 1
      have hdisj : Disjoint Λ (topSubset P_X (fiberFinset f i \ Λ) 1) :=
        Finset.disjoint_left.mpr fun _ hxΛ hxT ↦
          (Finset.mem_sdiff.mp (topSubset_subset P_X _ _ hxT)).2 hxΛ
      have hC_card : C.card ≤ l := by
        rw [Finset.card_union_of_disjoint hdisj, hΛ_card, card_topSubset]; omega
      obtain ⟨D, hCD, hD_card⟩ := Finset.exists_superset_card_eq hC_card hl
      have hC_le : pmfSetProb P_X C ≤ pmfSetProb P_X (topUnivSubset P_X l) :=
        (pmfSetProb_mono hCD).trans (pmfSetProb_le_topUnivSubset
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hD_card⟩))
      rw [pmfSetProb_union_disjoint hdisj] at hC_le; linarith
    have hsum_bound : ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) 1) ≤
        (Fintype.card Z : ℝ) * (pmfSetProb P_X (topUnivSubset P_X l) - pmfSetProb P_X Λ) := by
      refine (Finset.sum_le_sum fun i _ ↦ hfiber_bound i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_rfl]
    rw [upperBoundObj_eq, hΛ_card, show l - (l - 1) = 1 by omega]
    nlinarith [mul_le_mul_of_nonneg_left hsum_bound hρ₁_mem.1]
  have heq := cardSliceMax_eq_at_maximizerBreakpoint (P_X := P_X) (f := f) le_rfl hl₁ hl
  rw [Nat.sub_add_cancel hl₁] at heq
  exact absurd heq (ne_of_gt hstrict_slice)

/-- When all point probabilities `(P_X x).toReal` are strictly positive and
`1 ≤ l ≤ Fintype.card X`, the `(l - 1)`-cardinality slice maximum `cardSliceMax P_X f l ρ (l - 1)`
is strictly increasing on all `ρ : ℝ`. -/
theorem cardSliceMax_pred_strictMono_rho {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal)
    {f : X → Z} {l : ℕ} (hl₁ : 1 ≤ l) (hl : l ≤ Fintype.card X) :
    StrictMono (fun ρ ↦ cardSliceMax P_X f l ρ (l - 1)) := by
  classical
  intro r₁ r₂ hlt
  obtain ⟨Λ, hΛ_card, hΛ_eq⟩ :=
    exists_card_eq_achieves_cardSliceMax P_X f l r₁ (by omega : l - 1 ≤ Fintype.card X)
  have hex_out : (Finset.univ \ Λ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ Λ), Finset.card_univ]
    omega
  obtain ⟨x₀, hx₀⟩ := hex_out
  have hx₀_mem : x₀ ∈ fiberFinset f (f x₀) \ Λ :=
    Finset.mem_sdiff.mpr ⟨mem_fiberFinset_iff.mpr rfl, (Finset.mem_sdiff.mp hx₀).2⟩
  have htop_ne : (topSubset P_X (fiberFinset f (f x₀) \ Λ) 1).Nonempty := by
    rw [← Finset.card_pos, card_topSubset]
    have : 1 ≤ (fiberFinset f (f x₀) \ Λ).card := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
    omega
  let g : Z → ℝ := fun i ↦ pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) 1)
  have hslope_pos : 0 < ∑ i : Z, g i :=
    lt_of_lt_of_le (pmfSetProb_pos_of_nonempty hpos htop_ne)
      (Finset.single_le_sum (f := g) (fun _ _ ↦ pmfSetProb_nonneg P_X _) (Finset.mem_univ (f x₀)))
  have hstrict_Λ : upperBoundObj P_X f l r₁ Λ < upperBoundObj P_X f l r₂ Λ := by
    rw [upperBoundObj_eq, upperBoundObj_eq, hΛ_card, show l - (l - 1) = 1 by omega]
    dsimp only [g] at hslope_pos; nlinarith
  exact (hΛ_eq.symm.trans_lt hstrict_Λ).trans_le (upperBoundObj_le_cardSliceMax hΛ_card)

/-- Global root uniqueness for `j = 1`: when all point probabilities `(P_X x).toReal` are strictly
positive and `1 ≤ l ≤ Fintype.card X`, `cardSliceMax P_X f l ρ l = cardSliceMax P_X f l ρ (l - 1)`
holds if and only if `ρ = maximizerBreakpoint P_X f l 1`. -/
theorem maximizerBreakpoint_one_unique {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal)
    {f : X → Z} {l : ℕ} (hl₁ : 1 ≤ l) (hl : l ≤ Fintype.card X) {ρ : ℝ} :
    cardSliceMax P_X f l ρ l = cardSliceMax P_X f l ρ (l - 1) ↔
      ρ = maximizerBreakpoint P_X f l 1 := by
  have hat := cardSliceMax_eq_at_maximizerBreakpoint (P_X := P_X) (f := f) le_rfl hl₁ hl
  rw [Nat.sub_add_cancel hl₁] at hat
  refine ⟨fun heq ↦ ?_, fun hρ ↦ hρ ▸ hat⟩
  rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset hl] at heq hat
  exact (cardSliceMax_pred_strictMono_rho hpos (f := f) hl₁ hl).injective (heq.symm.trans hat)

/-- When `Z` is nontrivial, all point probabilities `(P_X x).toReal` are strictly positive, `f` is
surjective, and `1 ≤ l < Fintype.card X`, the first breakpoint `maximizerBreakpoint P_X f l 1` is
strictly less than `1`. -/
theorem maximizerBreakpoint_one_lt_one [Nontrivial Z] {P_X : PMF X}
    (hpos : ∀ x, 0 < (P_X x).toReal) {f : X → Z} (hf : Function.Surjective f)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl : l < Fintype.card X) :
    maximizerBreakpoint P_X f l 1 < 1 := by
  classical
  refine lt_of_le_of_ne (maximizerBreakpoint_mem_Icc hl.le 1).2 fun heq_one ↦ ?_
  let L := topUnivSubset P_X l
  have hL_card : L.card = l := card_topUnivSubset_of_le hl.le
  have hex_pair : ∃ x₀ ∈ L, ∃ y, y ∉ L ∧ f y ≠ f x₀ := by
    have hout_ne : (Finset.univ \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ L),
        Finset.card_univ, hL_card]; omega
    obtain ⟨y₁, hy₁_sdiff⟩ := hout_ne
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    by_cases hdiff : ∃ x₀ ∈ L, f y₁ ≠ f x₀
    · obtain ⟨x₀, hx₀, hne⟩ := hdiff
      exact ⟨x₀, hx₀, y₁, (Finset.mem_sdiff.mp hy₁_sdiff).2, hne⟩
    · push Not at hdiff
      obtain ⟨i₂, hi₂⟩ := exists_ne (f x₁)
      obtain ⟨y₂, hy₂⟩ := hf i₂
      exact ⟨x₁, hx₁, y₂,
        fun hy₂_m ↦ hi₂ (hy₂.symm.trans ((hdiff y₂ hy₂_m).symm.trans (hdiff x₁ hx₁))),
        hy₂ ▸ hi₂⟩
  obtain ⟨x₀, hx₀, y, hy_not, hne⟩ := hex_pair
  let Λ := L.erase x₀
  have hΛ_card : Λ.card = l - 1 := by rw [Finset.card_erase_of_mem hx₀, hL_card]
  have hL_prob : pmfSetProb P_X L = (P_X x₀).toReal + pmfSetProb P_X Λ := by
    rw [← Finset.insert_erase hx₀, pmfSetProb_insert_of_notMem (Finset.notMem_erase x₀ L)]
  let g : Z → ℝ := fun i ↦ pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) 1)
  have hsingle : ∀ z : X, z ∉ Λ → (P_X z).toReal ≤ g (f z) := fun z hz ↦ by
    have hm : z ∈ fiberFinset f (f z) \ Λ :=
      Finset.mem_sdiff.mpr ⟨mem_fiberFinset_iff.mpr rfl, hz⟩
    have hc : ({z} : Finset X) ∈ (fiberFinset f (f z) \ Λ).powersetCard 1 :=
      Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hm, Finset.card_singleton z⟩
    simpa only [pmfSetProb_singleton] using pmfSetProb_le_topSubset (P_X := P_X) hc
  have hsum_ge : (P_X x₀).toReal + (P_X y).toReal ≤ ∑ i : Z, g i := by
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({f x₀, f y} : Finset Z)) (f := g) (fun _ _ _ ↦ pmfSetProb_nonneg P_X _)
    rw [Finset.sum_pair hne.symm] at hpair
    linarith [hsingle x₀ (Finset.notMem_erase x₀ L),
      hsingle y (fun h ↦ hy_not (Finset.erase_subset x₀ L h))]
  have hstrict_one : cardSliceMax P_X f l 1 l < cardSliceMax P_X f l 1 (l - 1) := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset hl.le]
    have hΛ_le := upperBoundObj_le_cardSliceMax (P_X := P_X) (f := f) (l := l) (ρ := 1) hΛ_card
    rw [upperBoundObj_eq, hΛ_card, show l - (l - 1) = 1 by omega, one_mul] at hΛ_le
    dsimp only [g] at hsum_ge; linarith [hpos y]
  have hat := cardSliceMax_eq_at_maximizerBreakpoint (P_X := P_X) (f := f) le_rfl hl₁ hl.le
  rw [heq_one, Nat.sub_add_cancel hl₁] at hat
  exact absurd hat (ne_of_lt hstrict_one)

/-- For `l ≤ Fintype.card X` and `0 ≤ ρ ≤ maximizerBreakpoint P_X f l 1`, the upper bound
`listPrivacyUpperBound P_X f l ρ` simplifies to `1 - pmfSetProb P_X (topUnivSubset P_X l)`. -/
theorem listPrivacyUpperBound_eq_of_le_maximizerBreakpoint_one {P_X : PMF X} {f : X → Z}
    {l : ℕ} {ρ : ℝ} (hl : l ≤ Fintype.card X)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ maximizerBreakpoint P_X f l 1) :
    listPrivacyUpperBound P_X f l ρ = 1 - pmfSetProb P_X (topUnivSubset P_X l) := by
  have heq := cardSliceMax_eq_one_sub_listPrivacyUpperBound_of_mem_Icc
    (P_X := P_X) (f := f) (j := 0) (Nat.zero_le l) hl ⟨by rwa [maximizerBreakpoint_zero], hρ₁⟩
  rw [Nat.sub_zero, cardSliceMax_self_eq_pmfSetProb_topUnivSubset hl] at heq
  linarith

/-- For `l ≤ Fintype.card X` and `0 ≤ ρ ≤ maximizerBreakpoint P_X f l 1`, the global top-`l`
subset `topUnivSubset P_X l` maximizes `upperBoundObj P_X f l ρ`. -/
theorem isLambdaMaximizer_topUnivSubset_of_le_maximizerBreakpoint_one {P_X : PMF X}
    {f : X → Z} {l : ℕ} {ρ : ℝ} (hl : l ≤ Fintype.card X)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ maximizerBreakpoint P_X f l 1) :
    IsLambdaMaximizer P_X f l ρ (topUnivSubset P_X l) := by
  have hcard : (topUnivSubset P_X l).card = l := card_topUnivSubset_of_le hl
  have hobj := upperBoundObj_of_card_eq (P_X := P_X) (f := f) (ρ := ρ) hcard
  have hub := listPrivacyUpperBound_eq_of_le_maximizerBreakpoint_one (f := f) hl hρ₀ hρ₁
  refine isLambdaMaximizer_iff.mpr ⟨hcard.le, fun Λ' hΛ' ↦ ?_⟩
  linarith [listPrivacyUpperBound_le_one_sub_upperBoundObj (P_X := P_X) (f := f) (ρ := ρ) hΛ']

end BreakpointsAndMonotonicity

/-! ### Interior tie-selection and root-multiplicity counterexamples (`Fin 5 → Fin 3`) -/

section InteriorErrata

private noncomputable def erratumFiveReal : Fin 5 → ℝ := ![2 / 5, 1 / 5, 1 / 10, 1 / 5, 1 / 10]

private noncomputable def erratumFivePMF : PMF (Fin 5) :=
  ⟨fun x ↦ ENNReal.ofReal (erratumFiveReal x), by
    have hsum : (∑ x : Fin 5, ENNReal.ofReal (erratumFiveReal x)) = 1 := by
      rw [Fin.sum_univ_five]
      dsimp only [erratumFiveReal, Matrix.cons_val_zero, Matrix.cons_val_one]
      change ENNReal.ofReal (2 / 5) + ENNReal.ofReal (1 / 5) + ENNReal.ofReal (1 / 10) +
        ENNReal.ofReal (1 / 5) + ENNReal.ofReal (1 / 10) = 1
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact hsum ▸ hasSum_fintype _⟩

private lemma erratumFivePMF_toReal (x : Fin 5) :
    (erratumFivePMF x).toReal = erratumFiveReal x := by
  fin_cases x <;> dsimp [erratumFivePMF, erratumFiveReal] <;>
    exact ENNReal.toReal_ofReal (by norm_num)

private lemma erratumFivePMF_pos (x : Fin 5) : 0 < (erratumFivePMF x).toReal := by
  rw [erratumFivePMF_toReal]; fin_cases x <;> norm_num [erratumFiveReal]

private def erratumFiveMap : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

private lemma erratumFiveMap_surjective : Function.Surjective erratumFiveMap := fun i ↦ by
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩

private lemma fiberFinset_erratumFiveMap :
    fiberFinset erratumFiveMap 0 = {0} ∧
    fiberFinset erratumFiveMap 1 = {1, 2} ∧
    fiberFinset erratumFiveMap 2 = {3, 4} := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> simp [erratumFiveMap])

private lemma fiberTopProb_erratum_pair {i : Fin 3} {u v : Fin 5} (huv : u ≠ v)
    (hfi : fiberFinset erratumFiveMap i = {u, v}) (hu : erratumFiveReal u = 1 / 5)
    (hv : erratumFiveReal v = 1 / 10) (t : ℕ) :
    fiberTopProb erratumFivePMF erratumFiveMap i t =
      if t = 0 then 0 else if t = 1 then 1 / 5 else 3 / 10 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [fiberTopProb_zero]
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      have htop : IsTopSubset erratumFivePMF ({u, v} : Finset (Fin 5)) 1 {u} := by
        rw [isTopSubset_iff]
        refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v}),
          Finset.card_singleton u, fun x hx y hy hy_n ↦ ?_⟩
        rw [Finset.mem_singleton.mp hx]
        rcases Finset.mem_insert.mp hy with hyu | hyv
        · subst hyu; exact (hy_n (Finset.mem_singleton_self _)).elim
        · rw [Finset.mem_singleton.mp hyv, erratumFivePMF_toReal, erratumFivePMF_toReal, hu, hv]
          norm_num
      rw [fiberTopProb, hfi, ← pmfSetProb_eq_of_isTopSubset htop, pmfSetProb_singleton,
        erratumFivePMF_toReal, hu]
    · simp only [ht0, ht1, ↓reduceIte]
      have hc : (fiberFinset erratumFiveMap i).card = 2 := by rw [hfi]; exact Finset.card_pair huv
      rw [fiberTopProb_of_card_le (by omega), hfi,
        pmfSetProb_insert_of_notMem (Finset.notMem_singleton.mpr huv), pmfSetProb_singleton,
        erratumFivePMF_toReal, erratumFivePMF_toReal, hu, hv]
      norm_num

private lemma fiberTopProb_erratum_eval :
    (∀ t : ℕ, fiberTopProb erratumFivePMF erratumFiveMap 0 t = if t = 0 then 0 else 2 / 5) ∧
    (∀ t : ℕ, fiberTopProb erratumFivePMF erratumFiveMap 1 t =
      if t = 0 then 0 else if t = 1 then 1 / 5 else 3 / 10) ∧
    (∀ t : ℕ, fiberTopProb erratumFivePMF erratumFiveMap 2 t =
      if t = 0 then 0 else if t = 1 then 1 / 5 else 3 / 10) := by
  obtain ⟨hf0, hf1, hf2⟩ := fiberFinset_erratumFiveMap
  refine ⟨fun t ↦ ?_, fiberTopProb_erratum_pair (by decide) hf1 (by norm_num [erratumFiveReal])
    (by norm_num [erratumFiveReal]), fiberTopProb_erratum_pair (by decide) hf2
    (by norm_num [erratumFiveReal]) (by norm_num [erratumFiveReal])⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp [fiberTopProb_zero]
  · simp only [ht, ↓reduceIte]
    rw [fiberTopProb_of_card_le (by rw [hf0]; simp; omega), hf0, pmfSetProb_singleton,
      erratumFivePMF_toReal]; norm_num [erratumFiveReal]

private lemma upperBoundObj_erratum_witnesses (ρ : ℝ) :
    upperBoundObj erratumFivePMF erratumFiveMap 3 ρ {0} = 2 / 5 + 3 / 5 * ρ ∧
    upperBoundObj erratumFivePMF erratumFiveMap 3 ρ {1, 3} = 2 / 5 + 3 / 5 * ρ := by
  obtain ⟨hf0, hf1, hf2⟩ := fiberFinset_erratumFiveMap
  constructor
  · rw [upperBoundObj_eq, Fin.sum_univ_three, hf0, hf1, hf2,
      show ({0} : Finset (Fin 5)) \ {0} = ∅ by decide,
      show ({1, 2} : Finset (Fin 5)) \ {0} = {1, 2} by decide,
      show ({3, 4} : Finset (Fin 5)) \ {0} = {3, 4} by decide,
      Finset.card_singleton, show 3 - 1 = 2 by omega, topSubset_empty, pmfSetProb_empty,
      topSubset_of_card_le (by decide : ({1, 2} : Finset (Fin 5)).card ≤ 2),
      topSubset_of_card_le (by decide : ({3, 4} : Finset (Fin 5)).card ≤ 2),
      pmfSetProb_singleton, pmfSetProb_insert_of_notMem (by decide), pmfSetProb_singleton,
      pmfSetProb_insert_of_notMem (by decide), pmfSetProb_singleton]
    simp only [erratumFivePMF_toReal, erratumFiveReal, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  · rw [upperBoundObj_eq, Fin.sum_univ_three, hf0, hf1, hf2,
      show ({0} : Finset (Fin 5)) \ {1, 3} = {0} by decide,
      show ({1, 2} : Finset (Fin 5)) \ {1, 3} = {2} by decide,
      show ({3, 4} : Finset (Fin 5)) \ {1, 3} = {4} by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide, show 3 - 2 = 1 by omega,
      topSubset_of_card_le (by decide : ({0} : Finset (Fin 5)).card ≤ 1),
      topSubset_of_card_le (by decide : ({2} : Finset (Fin 5)).card ≤ 1),
      topSubset_of_card_le (by decide : ({4} : Finset (Fin 5)).card ≤ 1),
      pmfSetProb_insert_of_notMem (by decide), pmfSetProb_singleton, pmfSetProb_singleton,
      pmfSetProb_singleton, pmfSetProb_singleton]
    simp only [erratumFivePMF_toReal, erratumFiveReal, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring

private lemma cardSliceMax_erratum_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    cardSliceMax erratumFivePMF erratumFiveMap 3 ρ 1 = 2 / 5 + 3 / 5 * ρ := by
  obtain ⟨hf0, _, _⟩ := fiberFinset_erratumFiveMap
  obtain ⟨hF0, hF1, hF2⟩ := fiberTopProb_erratum_eval
  refine le_antisymm ?_ ((upperBoundObj_erratum_witnesses ρ).1 ▸
    upperBoundObj_le_cardSliceMax (Finset.card_singleton 0))
  rw [cardSliceMax_eq_sup'_fiberCardTuples hρ₀ hρ₁ (by simp), Finset.sup'_le_iff]
  intro a ha
  obtain ⟨ha_le, hsum⟩ := mem_fiberCardTuples_iff.mp ha
  rw [Fin.sum_univ_three] at hsum
  have h0 : a 0 ≤ 1 := by simpa [hf0] using ha_le 0
  have h1 : a 1 ≤ 1 := by omega
  have h2 : a 2 ≤ 1 := by omega
  rw [tupleSliceObj, Fin.sum_univ_three, hF0, hF0, hF1, hF1, hF2, hF2]
  interval_cases a 0 <;> interval_cases a 1 <;> interval_cases a 2 <;> try omega
  all_goals norm_num; linarith

private lemma cardSliceMax_erratum_two_of_ge {ρ : ℝ} (hρ_ge : 2 / 3 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    cardSliceMax erratumFivePMF erratumFiveMap 3 ρ 2 = 2 / 5 + 3 / 5 * ρ := by
  obtain ⟨hf0, hf1, hf2⟩ := fiberFinset_erratumFiveMap
  obtain ⟨hF0, hF1, hF2⟩ := fiberTopProb_erratum_eval
  refine le_antisymm ?_ ((upperBoundObj_erratum_witnesses ρ).2 ▸
    upperBoundObj_le_cardSliceMax (by decide : ({1, 3} : Finset (Fin 5)).card = 2))
  rw [cardSliceMax_eq_sup'_fiberCardTuples (by linarith) hρ₁ (by simp), Finset.sup'_le_iff]
  intro a ha
  obtain ⟨ha_le, hsum⟩ := mem_fiberCardTuples_iff.mp ha
  rw [Fin.sum_univ_three] at hsum
  have h0 : a 0 ≤ 1 := by simpa [hf0] using ha_le 0
  have h1 : a 1 ≤ 2 := by have := ha_le 1; rw [hf1] at this; exact this
  have h2 : a 2 ≤ 2 := by have := ha_le 2; rw [hf2] at this; exact this
  rw [tupleSliceObj, Fin.sum_univ_three, hF0, hF0, hF1, hF1, hF2, hF2]
  interval_cases a 0 <;> interval_cases a 1 <;> interval_cases a 2 <;> try omega
  all_goals norm_num; linarith

private lemma cardSliceMax_erratum_three (ρ : ℝ) :
    cardSliceMax erratumFivePMF erratumFiveMap 3 ρ 3 = 4 / 5 := by
  rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset (by simp), topUnivSubset_def]
  have htop : IsTopSubset erratumFivePMF Finset.univ 3 ({0, 1, 3} : Finset (Fin 5)) := by
    rw [isTopSubset_iff]
    refine ⟨Finset.subset_univ _, by decide, fun x hx y _ hy_not ↦ ?_⟩
    rw [erratumFivePMF_toReal, erratumFivePMF_toReal]
    have hx_ge : (1 / 5 : ℝ) ≤ erratumFiveReal x := by
      fin_cases x <;> simp_all [erratumFiveReal]
      norm_num
    have hy_le : erratumFiveReal y ≤ 1 / 10 := by fin_cases y <;> simp_all [erratumFiveReal]
    linarith
  rw [← pmfSetProb_eq_of_isTopSubset htop,
    pmfSetProb_insert_of_notMem (by decide), pmfSetProb_insert_of_notMem (by decide),
    pmfSetProb_singleton]
  simp only [erratumFivePMF_toReal, erratumFiveReal, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma one_sub_listPrivacyUpperBound_erratum_of_ge {ρ : ℝ}
    (hρ_ge : 2 / 3 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    1 - listPrivacyUpperBound erratumFivePMF erratumFiveMap 3 ρ = 2 / 5 + 3 / 5 * ρ := by
  have hρ₀ : 0 ≤ ρ := by linarith
  obtain ⟨hF0, hF1, hF2⟩ := fiberTopProb_erratum_eval
  rw [one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax (by simp)]
  refine le_antisymm ?_ (cardSliceMax_erratum_one hρ₀ hρ₁ ▸
    Finset.le_sup' (cardSliceMax erratumFivePMF erratumFiveMap 3 ρ) (by decide))
  rw [Finset.sup'_le_iff]
  intro m hm
  have hm_le : m ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  interval_cases m
  · rw [cardSliceMax_eq_sup'_fiberCardTuples hρ₀ hρ₁ (by simp), Finset.sup'_le_iff]
    intro a ha
    obtain ⟨_, hsum⟩ := mem_fiberCardTuples_iff.mp ha
    rw [Fin.sum_univ_three] at hsum
    rw [tupleSliceObj, Fin.sum_univ_three, show a 0 = 0 by omega, show a 1 = 0 by omega,
      show a 2 = 0 by omega, hF0, hF0, hF1, hF1, hF2, hF2]; norm_num; linarith
  · rw [cardSliceMax_erratum_one hρ₀ hρ₁]
  · rw [cardSliceMax_erratum_two_of_ge hρ_ge hρ₁]
  · rw [cardSliceMax_erratum_three ρ]; linarith

/-- Concrete interior counterexample on `Fin 5 → Fin 3`: under strictly positive `P_X`, surjective
`f = ![0, 1, 1, 2, 2]`, and `0 < ρ₁ = 7 / 10 < ρ₂ = 18 / 25 < 1`, both `Λ₁ = {0}` at `ρ₁` and
`Λ₂ = {1, 3}` at `ρ₂` maximize `upperBoundObj P_X f 3`, yet `Λ₂.card = 2 > 1 = Λ₁.card`. -/
theorem not_forall_isLambdaMaximizer_card_antitone_on_Ioo :
    ¬ ∀ (P_X : PMF (Fin 5)) (f : Fin 5 → Fin 3) (ρ₁ ρ₂ : ℝ) (Λ₁ Λ₂ : Finset (Fin 5)),
      (∀ x, 0 < (P_X x).toReal) → Function.Surjective f →
      0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < 1 →
      IsLambdaMaximizer P_X f 3 ρ₁ Λ₁ → IsLambdaMaximizer P_X f 3 ρ₂ Λ₂ →
      Λ₂.card ≤ Λ₁.card := by
  intro hall
  have hmax₁ : IsLambdaMaximizer erratumFivePMF erratumFiveMap 3 (7 / 10) {0} := by
    refine isLambdaMaximizer_iff.mpr ⟨by decide, fun Λ' hΛ' ↦ ?_⟩
    rw [(upperBoundObj_erratum_witnesses (7 / 10)).1]
    linarith [listPrivacyUpperBound_le_one_sub_upperBoundObj
      (P_X := erratumFivePMF) (f := erratumFiveMap) (ρ := 7 / 10) hΛ',
      one_sub_listPrivacyUpperBound_erratum_of_ge (ρ := 7 / 10) (by norm_num) (by norm_num)]
  have hmax₂ : IsLambdaMaximizer erratumFivePMF erratumFiveMap 3 (18 / 25) {1, 3} := by
    refine isLambdaMaximizer_iff.mpr ⟨by decide, fun Λ' hΛ' ↦ ?_⟩
    rw [(upperBoundObj_erratum_witnesses (18 / 25)).2]
    linarith [listPrivacyUpperBound_le_one_sub_upperBoundObj
      (P_X := erratumFivePMF) (f := erratumFiveMap) (ρ := 18 / 25) hΛ',
      one_sub_listPrivacyUpperBound_erratum_of_ge (ρ := 18 / 25) (by norm_num) (by norm_num)]
  exact absurd (hall erratumFivePMF erratumFiveMap (7 / 10) (18 / 25) {0} {1, 3}
    erratumFivePMF_pos erratumFiveMap_surjective (by norm_num) (by norm_num) (by norm_num)
    hmax₁ hmax₂) (by decide)

/-- Concrete interior counterexample to uniqueness of the adjacent-slice root equation: on `Fin 5`
with strictly positive `P_X`, surjective `f = ![0, 1, 1, 2, 2] : Fin 5 → Fin 3`, `l = 3`, and
`j = 2`, `cardSliceMax P_X f 3 ρ 2 = cardSliceMax P_X f 3 ρ 1` holds for every
`ρ ∈ Set.Icc (2 / 3 : ℝ) 1` (producing distinct interior roots `2 / 3` and `3 / 4` in
`Set.Ioo 0 1`), while `maximizerBreakpoint P_X f 3 2 = 2 / 3` selects the canonical least root. -/
theorem not_unique_cardSliceMax_eq_solution :
    ∃ (P_X : PMF (Fin 5)) (f : Fin 5 → Fin 3) (l j : ℕ),
      (∀ x, 0 < (P_X x).toReal) ∧ Function.Surjective f ∧
      1 ≤ j ∧ j ≤ l ∧ l < Fintype.card (Fin 5) ∧
      maximizerBreakpoint P_X f l j = 2 / 3 ∧
      (∀ ρ ∈ Set.Icc (2 / 3 : ℝ) 1,
        cardSliceMax P_X f l ρ (l - j + 1) = cardSliceMax P_X f l ρ (l - j)) ∧
      ∃ ρ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ₂ ∈ Set.Ioo (0 : ℝ) 1, ρ₁ ≠ ρ₂ ∧
        cardSliceMax P_X f l ρ₁ (l - j + 1) = cardSliceMax P_X f l ρ₁ (l - j) ∧
        cardSliceMax P_X f l ρ₂ (l - j + 1) = cardSliceMax P_X f l ρ₂ (l - j) := by
  have heq_on_Icc : ∀ ρ ∈ Set.Icc (2 / 3 : ℝ) 1,
      cardSliceMax erratumFivePMF erratumFiveMap 3 ρ 2 =
        cardSliceMax erratumFivePMF erratumFiveMap 3 ρ 1 := fun ρ hρ ↦ by
    rw [cardSliceMax_erratum_two_of_ge hρ.1 hρ.2,
      cardSliceMax_erratum_one (by linarith [hρ.1]) hρ.2]
  have hbp_two : maximizerBreakpoint erratumFivePMF erratumFiveMap 3 2 = 2 / 3 := by
    refine le_antisymm
      (maximizerBreakpoint_le_of_cardSliceMax_eq (by omega) (by omega)
        ⟨by norm_num, by norm_num⟩ (heq_on_Icc (2 / 3) ⟨le_rfl, by norm_num⟩)) ?_
    have hbp1 : maximizerBreakpoint erratumFivePMF erratumFiveMap 3 1 = 2 / 3 := by
      refine ((maximizerBreakpoint_one_unique erratumFivePMF_pos (f := erratumFiveMap)
        (l := 3) (by omega) (by simp)).mp ?_).symm
      rw [cardSliceMax_erratum_three, cardSliceMax_erratum_two_of_ge le_rfl (by norm_num)]
      norm_num
    rw [← hbp1]
    exact maximizerBreakpoint_mono (by simp) (by omega : 1 ≤ 2)
  exact ⟨erratumFivePMF, erratumFiveMap, 3, 2, erratumFivePMF_pos, erratumFiveMap_surjective,
    by omega, by omega, by simp, hbp_two, heq_on_Icc,
    2 / 3, ⟨by norm_num, by norm_num⟩, 3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num,
    heq_on_Icc (2 / 3) ⟨le_rfl, by norm_num⟩, heq_on_Icc (3 / 4) ⟨by norm_num, by norm_num⟩⟩

end InteriorErrata

end Papers.arxiv_2307_05828
