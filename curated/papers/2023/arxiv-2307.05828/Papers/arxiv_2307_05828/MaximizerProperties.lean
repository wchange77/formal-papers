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

public import Papers.arxiv_2307_05828.TopSubsets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Properties of List-Privacy Upper-Bound Maximizers

This module establishes the structural and endpoint monotonicity properties of maximizers `Λ`
(`IsLambdaMaximizer`) and fixed-cardinality slice maxima `cardSliceMax` for the list-privacy
converse objective `upperBoundObj`, together with sharp counterexamples documenting the `ρ = 1`
boundary subtleties of the informal source:

1. **Fiber-top structure**: every maximizer on `0 ≤ ρ < 1` intersects each fiber `fiberFinset f i`
   in a top-probability subset (`IsLambdaMaximizer.isTopSubset_inter_fiberFinset`), canonical
   fiber-top maximizers exist on all `0 ≤ ρ ≤ 1` (`exists_isLambdaMaximizer_inter_eq_topSubset`),
   and arbitrary maximizers at `ρ = 1` can violate the fiber-top property
   (`not_forall_isLambdaMaximizer_isTopSubset_at_one`).
2. **Binary residual fiber capacity**: for `f : X → Fin 2`, `l < Fintype.card X`, strict positivity
   of `P_X`, and `0 ≤ ρ < 1`, every maximizer satisfies `l - Λ.card ≤ (fiberFinset f i \ Λ).card`
   (`IsLambdaMaximizer.sub_card_le_card_sdiff_fiberFinset`); canonical binary maximizers satisfying
   both fiber-top and residual-capacity properties exist for all `0 ≤ ρ ≤ 1`
   (`exists_canonical_binary_isLambdaMaximizer`), whereas `Λ = ∅` refutes universal validity at
   `ρ = 1` (`not_forall_binary_isLambdaMaximizer_sub_card_le_at_one`).
3. **Endpoint slice monotonicity and minimum maximizer cardinality**: exact evaluation and strict
   monotonicity of `cardSliceMax` at `ρ = 0`, antitonicity at `ρ = 1`, exact characterization of
   maximizer cardinalities at `ρ = 0` (`IsLambdaMaximizer.card_eq_of_zero_rho`), the canonical
   minimum maximizer cardinality `minMaximizerCard` and its endpoint values at `ρ = 0, 1`, plus
   disproof of the universal `ρ = 1` cardinality upper bound
   (`not_forall_isLambdaMaximizer_card_le_sub_min_fiber_at_one`).

## Main declarations

* `Papers.arxiv_2307_05828.IsLambdaMaximizer.isTopSubset_inter_fiberFinset`,
  `Papers.arxiv_2307_05828.exists_isLambdaMaximizer_inter_eq_topSubset`,
  `Papers.arxiv_2307_05828.not_forall_isLambdaMaximizer_isTopSubset_at_one`: fiber-top structure of
  maximizers and `ρ = 1` counterexample.
* `Papers.arxiv_2307_05828.IsLambdaMaximizer.sub_card_le_card_sdiff_fiberFinset`,
  `Papers.arxiv_2307_05828.exists_canonical_binary_isLambdaMaximizer`,
  `not_forall_binary_isLambdaMaximizer_sub_card_le_at_one`: binary residual fiber
  capacity and `ρ = 1` counterexample.
* `Papers.arxiv_2307_05828.cardSliceMax_zero_rho_eq`,
  `Papers.arxiv_2307_05828.cardSliceMax_zero_rho_strictMono`,
  `Papers.arxiv_2307_05828.cardSliceMax_one_rho_antitone`,
  `IsLambdaMaximizer.card_eq_of_zero_rho`, `minMaximizerCard`,
  `Papers.arxiv_2307_05828.exists_isLambdaMaximizer_card_eq_minMaximizerCard`,
  `Papers.arxiv_2307_05828.minMaximizerCard_le_card_of_isLambdaMaximizer`,
  `Papers.arxiv_2307_05828.minMaximizerCard_zero`, `Papers.arxiv_2307_05828.minMaximizerCard_one`,
  `not_forall_isLambdaMaximizer_card_le_sub_min_fiber_at_one`: endpoint slice
  monotonicity, minimum maximizer cardinality, and `ρ = 1` cardinality counterexample.

## Source correspondence

* `an-pn-IT2024.tex`:
  - Fiber-top property (`\label{lem:list_priv_ub}`(i), `\label{eq:property}`,
    `\label{app:lemma-pf}`, `\label{eq:3.8}`): `IsLambdaMaximizer.isTopSubset_inter_fiberFinset`,
    `exists_isLambdaMaximizer_inter_eq_topSubset`.
  - Binary residual fiber bound (`\label{lem:list_priv_ub}`(ii), `\label{eq:l-rho-not-empty}`,
    `\label{eq:eqn-contradiction}`–`\label{eq:vkadskcnslakc}`):
    `IsLambdaMaximizer.sub_card_le_card_sdiff_fiberFinset`,
    `exists_canonical_binary_isLambdaMaximizer`.
  - Endpoint slice behavior and minimum maximizer cardinality (`\label{lem:list_priv_ub}`(iv),
    `\label{app:lemma-pf}`): `cardSliceMax_zero_rho_eq`, `cardSliceMax_zero_rho_strictMono`,
    `cardSliceMax_one_rho_antitone`, `IsLambdaMaximizer.card_eq_of_zero_rho`, `minMaximizerCard`,
    `minMaximizerCard_zero`, `minMaximizerCard_one`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05828

/-! ### Private fiber-decomposition backbone -/

section SingleFiberHelpers

variable {X Z : Type*} [Fintype X]

private noncomputable def fiberTopProb (P_X : PMF X) (f : X → Z) (i : Z) (t : ℕ) : ℝ :=
  pmfSetProb P_X (topSubset P_X (fiberFinset f i) t)

private lemma fiberTopProb_zero (P_X : PMF X) (f : X → Z) (i : Z) :
    fiberTopProb P_X f i 0 = 0 := by
  simp [fiberTopProb]

private lemma fiberTopProb_mono {P_X : PMF X} {f : X → Z} {i : Z} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    fiberTopProb P_X f i t₁ ≤ fiberTopProb P_X f i t₂ :=
  pmfSetProb_mono (topSubset_mono h)

private lemma fiberTopProb_of_card_le {P_X : PMF X} {f : X → Z} {i : Z} {t : ℕ}
    (ht : (fiberFinset f i).card ≤ t) :
    fiberTopProb P_X f i t = pmfSetProb P_X (fiberFinset f i) := by
  rw [fiberTopProb, topSubset_of_card_le ht]

private lemma fiberTopProb_strictMono_of_pos {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal)
    {f : X → Z} {i : Z} {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (ht₂ : t₂ ≤ (fiberFinset f i).card) :
    fiberTopProb P_X f i t₁ < fiberTopProb P_X f i t₂ := by
  refine pmfSetProb_strictMono_of_pos hpos (Finset.ssubset_iff_subset_ne.mpr
    ⟨topSubset_mono hlt.le, fun heq ↦ ?_⟩)
  have h1 := card_topSubset_of_le (P_X := P_X) (hlt.le.trans ht₂)
  have h2 := card_topSubset_of_le (P_X := P_X) ht₂
  rw [heq] at h1
  omega

private lemma disjoint_topSubset_fiberFinset {P_X : PMF X} {f : X → Z} {a : Z → ℕ} {i j : Z}
    (hij : i ≠ j) :
    Disjoint (topSubset P_X (fiberFinset f i) (a i))
      (topSubset P_X (fiberFinset f j) (a j)) :=
  (disjoint_fiberFinset hij).mono (topSubset_subset _ _ _) (topSubset_subset _ _ _)

private lemma fiber_union_mem_powersetCard [DecidableEq X] (P_X : PMF X) (f : X → Z) (l : ℕ)
    (Λ : Finset X) (i : Z) :
    (Λ ∩ fiberFinset f i) ∪ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card) ∈
      (fiberFinset f i).powersetCard
        (min ((Λ ∩ fiberFinset f i).card + (l - Λ.card)) (fiberFinset f i).card) := by
  have hdisj : Disjoint (Λ ∩ fiberFinset f i)
      (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) := by
    refine Finset.disjoint_left.mpr fun x hxB hxC ↦ ?_
    exact (Finset.mem_sdiff.mp (topSubset_subset P_X _ _ hxC)).2 (Finset.mem_inter.mp hxB).1
  have hsub : (Λ ∩ fiberFinset f i) ∪ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card) ⊆
      fiberFinset f i :=
    Finset.union_subset Finset.inter_subset_right
      ((topSubset_subset P_X _ _).trans Finset.sdiff_subset)
  have hsdiff_card : (fiberFinset f i \ Λ).card =
      (fiberFinset f i).card - (Λ ∩ fiberFinset f i).card := by
    rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := Λ)),
      Finset.sdiff_inter_self_right]
  have hle : (Λ ∩ fiberFinset f i).card ≤ (fiberFinset f i).card :=
    Finset.card_le_card Finset.inter_subset_right
  refine Finset.mem_powersetCard.mpr ⟨hsub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, card_topSubset, hsdiff_card]
  omega

private lemma fiber_term_le_canonical [DecidableEq X] {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (Λ : Finset X) (i : Z) :
    (1 - ρ) * pmfSetProb P_X (Λ ∩ fiberFinset f i) +
        ρ * pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
          topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) ≤
      (1 - ρ) * fiberTopProb P_X f i (Λ ∩ fiberFinset f i).card +
        ρ * fiberTopProb P_X f i ((Λ ∩ fiberFinset f i).card + (l - Λ.card)) := by
  have hB : pmfSetProb P_X (Λ ∩ fiberFinset f i) ≤
      fiberTopProb P_X f i (Λ ∩ fiberFinset f i).card :=
    pmfSetProb_le_topSubset (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩)
  have hBC : pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
        topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) ≤
      fiberTopProb P_X f i ((Λ ∩ fiberFinset f i).card + (l - Λ.card)) := by
    have hle := pmfSetProb_le_topSubset (P_X := P_X) (fiber_union_mem_powersetCard P_X f l Λ i)
    rwa [topSubset_min_card] at hle
  exact add_le_add (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hρ₁))
    (mul_le_mul_of_nonneg_left hBC hρ₀)

end SingleFiberHelpers

section FiberBackbone

variable {X Z : Type*} [Fintype X] [Fintype Z]

private noncomputable def canonicalFiberUnion [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (a : Z → ℕ) : Finset X :=
  Finset.univ.biUnion (fun i ↦ topSubset P_X (fiberFinset f i) (a i))

private lemma canonicalFiberUnion_inter_fiberFinset [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (a : Z → ℕ) (i : Z) :
    canonicalFiberUnion P_X f a ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) (a i) := by
  ext x
  simp only [canonicalFiberUnion, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_fiberFinset_iff]
  constructor
  · rintro ⟨⟨j, hxj⟩, rfl⟩
    have hfx : f x = j := mem_fiberFinset_iff.mp (topSubset_subset P_X _ _ hxj)
    rwa [hfx]
  · intro hxi
    exact ⟨⟨i, hxi⟩, mem_fiberFinset_iff.mp (topSubset_subset P_X _ _ hxi)⟩

private lemma sdiff_canonicalFiberUnion_eq [DecidableEq X] (P_X : PMF X) (f : X → Z) (a : Z → ℕ)
    (i : Z) :
    fiberFinset f i \ canonicalFiberUnion P_X f a =
      fiberFinset f i \ topSubset P_X (fiberFinset f i) (a i) := by
  rw [← Finset.sdiff_inter_self_right, canonicalFiberUnion_inter_fiberFinset]

private lemma card_canonicalFiberUnion [DecidableEq X] {P_X : PMF X} {f : X → Z} {a : Z → ℕ}
    (ha : ∀ i : Z, a i ≤ (fiberFinset f i).card) :
    (canonicalFiberUnion P_X f a).card = ∑ i : Z, a i := by
  rw [canonicalFiberUnion, Finset.card_biUnion (fun _ _ _ _ hij ↦
    disjoint_topSubset_fiberFinset hij)]
  exact Finset.sum_congr rfl fun i _ ↦ card_topSubset_of_le (ha i)

private lemma pmfSetProb_canonicalFiberUnion [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (a : Z → ℕ) :
    pmfSetProb P_X (canonicalFiberUnion P_X f a) = ∑ i : Z, fiberTopProb P_X f i (a i) := by
  rw [pmfSetProb_def, canonicalFiberUnion, Finset.sum_biUnion (fun _ _ _ _ hij ↦
    disjoint_topSubset_fiberFinset hij)]
  exact Finset.sum_congr rfl fun i _ ↦ (pmfSetProb_def P_X _).symm

private lemma upperBoundObj_canonicalFiberUnion [DecidableEq X] {P_X : PMF X} {f : X → Z}
    {l : ℕ} {ρ : ℝ} {a : Z → ℕ} (ha : ∀ i : Z, a i ≤ (fiberFinset f i).card) :
    upperBoundObj P_X f l ρ (canonicalFiberUnion P_X f a) =
      ∑ i : Z, ((1 - ρ) * fiberTopProb P_X f i (a i) +
        ρ * fiberTopProb P_X f i (a i + (l - ∑ j : Z, a j))) := by
  rw [upperBoundObj_eq, card_canonicalFiberUnion ha, pmfSetProb_canonicalFiberUnion,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sdiff_canonicalFiberUnion_eq]
  have hunion := union_topSubset_sdiff P_X (fiberFinset f i) (a i) (l - ∑ j : Z, a j)
  have hdisj := disjoint_topSubset_sdiff P_X (fiberFinset f i) (a i) (l - ∑ j : Z, a j)
  have hprob : fiberTopProb P_X f i (a i) +
      pmfSetProb P_X (topSubset P_X (fiberFinset f i \ topSubset P_X (fiberFinset f i) (a i))
        (l - ∑ j : Z, a j)) =
      fiberTopProb P_X f i (a i + (l - ∑ j : Z, a j)) := by
    dsimp only [fiberTopProb]
    rw [← pmfSetProb_union_disjoint hdisj, hunion]
  have hprob' : pmfSetProb P_X (topSubset P_X (fiberFinset f i \ topSubset P_X (fiberFinset f i)
        (a i)) (l - ∑ j : Z, a j)) =
      fiberTopProb P_X f i (a i + (l - ∑ j : Z, a j)) - fiberTopProb P_X f i (a i) :=
    eq_sub_of_add_eq' hprob
  rw [hprob']
  ring

private lemma biUnion_inter_fiberFinset [DecidableEq X] (f : X → Z) (Λ : Finset X) :
    Finset.univ.biUnion (fun i ↦ Λ ∩ fiberFinset f i) = Λ := by
  ext x
  simp

private lemma sum_card_inter_fiberFinset [DecidableEq X] (f : X → Z) (Λ : Finset X) :
    ∑ i : Z, (Λ ∩ fiberFinset f i).card = Λ.card := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset Z), ∀ j ∈ (Finset.univ : Finset Z), i ≠ j →
      Disjoint (Λ ∩ fiberFinset f i) (Λ ∩ fiberFinset f j) :=
    fun _ _ _ _ hij ↦ (disjoint_fiberFinset hij).mono Finset.inter_subset_right
      Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj, biUnion_inter_fiberFinset]

private lemma pmfSetProb_eq_sum_inter_fiberFinset [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (Λ : Finset X) :
    pmfSetProb P_X Λ = ∑ i : Z, pmfSetProb P_X (Λ ∩ fiberFinset f i) := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset Z), ∀ j ∈ (Finset.univ : Finset Z), i ≠ j →
      Disjoint (Λ ∩ fiberFinset f i) (Λ ∩ fiberFinset f j) :=
    fun _ _ _ _ hij ↦ (disjoint_fiberFinset hij).mono Finset.inter_subset_right
      Finset.inter_subset_right
  nth_rw 1 [← biUnion_inter_fiberFinset f Λ]
  simp_rw [pmfSetProb_def]
  rw [Finset.sum_biUnion hdisj]

private lemma upperBoundObj_eq_sum_fiber_terms [DecidableEq X] (P_X : PMF X) (f : X → Z) (l : ℕ)
    (ρ : ℝ) (Λ : Finset X) :
    upperBoundObj P_X f l ρ Λ = ∑ i : Z,
      ((1 - ρ) * pmfSetProb P_X (Λ ∩ fiberFinset f i) +
        ρ * pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
          topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card))) := by
  rw [upperBoundObj_eq, pmfSetProb_eq_sum_inter_fiberFinset P_X f Λ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdisj : Disjoint (Λ ∩ fiberFinset f i)
      (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) := by
    refine Finset.disjoint_left.mpr fun x hxB hxC ↦ ?_
    exact (Finset.mem_sdiff.mp (topSubset_subset P_X _ _ hxC)).2 (Finset.mem_inter.mp hxB).1
  rw [pmfSetProb_union_disjoint hdisj]
  ring

private lemma upperBoundObj_le_canonicalFiberUnion_self [DecidableEq X] {P_X : PMF X} {f : X → Z}
    {l : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (Λ : Finset X) :
    upperBoundObj P_X f l ρ Λ ≤
      upperBoundObj P_X f l ρ
        (canonicalFiberUnion P_X f (fun i ↦ (Λ ∩ fiberFinset f i).card)) := by
  have ha : ∀ i : Z, (Λ ∩ fiberFinset f i).card ≤ (fiberFinset f i).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  rw [upperBoundObj_eq_sum_fiber_terms, upperBoundObj_canonicalFiberUnion ha]
  simp_rw [sum_card_inter_fiberFinset f Λ]
  exact Finset.sum_le_sum fun i _ ↦ fiber_term_le_canonical hρ₀ hρ₁ Λ i

end FiberBackbone

/-! ### Fiber-top structure of maximizers and `ρ = 1` counterexample -/

section FiberTopMaximizers

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- For `0 ≤ ρ < 1`, every maximizer `Λ` of `upperBoundObj P_X f l ρ` intersects each preimage
fiber `fiberFinset f i` in a top-probability subset of that fiber. -/
theorem IsLambdaMaximizer.isTopSubset_inter_fiberFinset [DecidableEq X] {P_X : PMF X} {f : X → Z}
    {l : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) {Λ : Finset X}
    (hΛ : IsLambdaMaximizer P_X f l ρ Λ) (i : Z) :
    IsTopSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card (Λ ∩ fiberFinset f i) := by
  obtain ⟨hΛ_card, hΛ_max⟩ := isLambdaMaximizer_iff.mp hΛ
  let a : Z → ℕ := fun j ↦ (Λ ∩ fiberFinset f j).card
  have ha : ∀ j : Z, a j ≤ (fiberFinset f j).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  have hcard : (canonicalFiberUnion P_X f a).card ≤ l := by
    rw [card_canonicalFiberUnion ha, sum_card_inter_fiberFinset]
    exact hΛ_card
  have hsum_a : ∑ j : Z, a j = Λ.card := sum_card_inter_fiberFinset f Λ
  have hmax_le := hΛ_max (canonicalFiberUnion P_X f a) hcard
  rw [upperBoundObj_canonicalFiberUnion ha, hsum_a, upperBoundObj_eq_sum_fiber_terms] at hmax_le
  have hterm_eq : (1 - ρ) * pmfSetProb P_X (Λ ∩ fiberFinset f i) +
        ρ * pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
          topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) =
      (1 - ρ) * fiberTopProb P_X f i (a i) +
        ρ * fiberTopProb P_X f i (a i + (l - Λ.card)) := by
    have hsum_eq : ∑ j : Z,
        ((1 - ρ) * pmfSetProb P_X (Λ ∩ fiberFinset f j) +
          ρ * pmfSetProb P_X ((Λ ∩ fiberFinset f j) ∪
            topSubset P_X (fiberFinset f j \ Λ) (l - Λ.card))) =
        ∑ j : Z, ((1 - ρ) * fiberTopProb P_X f j (a j) +
          ρ * fiberTopProb P_X f j (a j + (l - Λ.card))) :=
      le_antisymm (Finset.sum_le_sum fun j _ ↦ fiber_term_le_canonical hρ₀ hρ₁.le Λ j) hmax_le
    exact (Finset.sum_eq_sum_iff_of_le
      (fun j _ ↦ fiber_term_le_canonical hρ₀ hρ₁.le Λ j)).mp hsum_eq i (Finset.mem_univ i)
  have hBC : pmfSetProb P_X ((Λ ∩ fiberFinset f i) ∪
        topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) ≤
      fiberTopProb P_X f i (a i + (l - Λ.card)) := by
    have hle := pmfSetProb_le_topSubset (P_X := P_X) (fiber_union_mem_powersetCard P_X f l Λ i)
    rwa [topSubset_min_card] at hle
  have hB : pmfSetProb P_X (Λ ∩ fiberFinset f i) ≤ fiberTopProb P_X f i (a i) :=
    pmfSetProb_le_topSubset (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩)
  have hB_eq : pmfSetProb P_X (Λ ∩ fiberFinset f i) = fiberTopProb P_X f i (a i) := by
    have hmul_BC := mul_le_mul_of_nonneg_left hBC hρ₀
    have h1 : 0 < 1 - ρ := sub_pos.mpr hρ₁
    nlinarith
  rw [isTopSubset_def, isTopWeightSubset_iff_max_sum (ha i)]
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩, fun C hC ↦ ?_⟩
  rw [← pmfSetProb_def, ← pmfSetProb_def, hB_eq]
  exact pmfSetProb_le_topSubset hC

/-- For every `0 ≤ ρ ≤ 1`, there exists a canonical maximizer `Λ` of `upperBoundObj P_X f l ρ`
whose intersection with each fiber `fiberFinset f i` equals the canonical `topSubset`. -/
theorem exists_isLambdaMaximizer_inter_eq_topSubset [DecidableEq X] (P_X : PMF X) (f : X → Z)
    (l : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ∃ Λ : Finset X, IsLambdaMaximizer P_X f l ρ Λ ∧
      (∀ i : Z, Λ ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card) ∧
      Λ = Finset.univ.biUnion
        (fun i ↦ topSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card) := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isLambdaMaximizer P_X f l ρ
  obtain ⟨hΛ₀_card, hΛ₀_max⟩ := isLambdaMaximizer_iff.mp hΛ₀
  let a : Z → ℕ := fun i ↦ (Λ₀ ∩ fiberFinset f i).card
  have ha : ∀ i : Z, a i ≤ (fiberFinset f i).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  let Λ := canonicalFiberUnion P_X f a
  have hcard : Λ.card ≤ l := by
    rw [card_canonicalFiberUnion ha, sum_card_inter_fiberFinset]
    exact hΛ₀_card
  have hmax : IsLambdaMaximizer P_X f l ρ Λ :=
    isLambdaMaximizer_iff.mpr ⟨hcard, fun Λ' hΛ' ↦
      (hΛ₀_max Λ' hΛ').trans (upperBoundObj_le_canonicalFiberUnion_self hρ₀ hρ₁ Λ₀)⟩
  have hinter : ∀ i : Z,
      Λ ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card := by
    intro i
    have hi := canonicalFiberUnion_inter_fiberFinset P_X f a i
    rw [hi, card_topSubset_of_le (ha i)]
  refine ⟨Λ, hmax, hinter, ?_⟩
  nth_rw 1 [← biUnion_inter_fiberFinset f Λ]
  exact Finset.biUnion_congr rfl fun i _ ↦ hinter i

private noncomputable def erratumThreeElemWeights : Fin 3 → ℝ≥0∞ :=
  ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (3 / 10), ENNReal.ofReal (1 / 5)]

private noncomputable def erratumThreeElemPMF : PMF (Fin 3) :=
  ⟨erratumThreeElemWeights, by
    have hsum : (∑ x : Fin 3, erratumThreeElemWeights x) = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [erratumThreeElemWeights]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact hsum ▸ hasSum_fintype erratumThreeElemWeights⟩

private lemma erratumThreeElemPMF_toReal_zero : (erratumThreeElemPMF 0).toReal = 1 / 2 :=
  ENNReal.toReal_ofReal (by norm_num)

private lemma erratumThreeElemPMF_toReal_one : (erratumThreeElemPMF 1).toReal = 3 / 10 :=
  ENNReal.toReal_ofReal (by norm_num)

private lemma erratumThreeElemPMF_toReal_two : (erratumThreeElemPMF 2).toReal = 1 / 5 :=
  ENNReal.toReal_ofReal (by norm_num)

private lemma erratumThreeElemPMF_pos (x : Fin 3) : 0 < (erratumThreeElemPMF x).toReal := by
  fin_cases x <;> dsimp
  · rw [erratumThreeElemPMF_toReal_zero]; norm_num
  · rw [erratumThreeElemPMF_toReal_one]; norm_num
  · rw [erratumThreeElemPMF_toReal_two]; norm_num

private def erratumThreeElemMap : Fin 3 → Fin 2 := ![0, 0, 1]

private lemma erratumThreeElemMap_surjective : Function.Surjective erratumThreeElemMap := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private lemma fiberFinset_erratumThreeElemMap_zero :
    fiberFinset erratumThreeElemMap 0 = {0, 1} := by
  ext x; fin_cases x <;> simp [erratumThreeElemMap]

private lemma fiberFinset_erratumThreeElemMap_one :
    fiberFinset erratumThreeElemMap 1 = {2} := by
  ext x; fin_cases x <;> simp [erratumThreeElemMap]

private lemma upperBoundObj_le_one_at_one {P_X : PMF X} {f : X → Z} {l : ℕ} (Λ : Finset X) :
    upperBoundObj P_X f l 1 Λ ≤ 1 := by
  classical
  have hle := upperBoundObj_le_canonicalFiberUnion_self (P_X := P_X) (f := f) (l := l) (ρ := 1)
    zero_le_one le_rfl Λ
  have ha : ∀ i : Z, (Λ ∩ fiberFinset f i).card ≤ (fiberFinset f i).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  rw [upperBoundObj_canonicalFiberUnion ha] at hle
  simp only [sub_self, zero_mul, zero_add, one_mul] at hle
  refine hle.trans ?_
  rw [← sum_pmfSetProb_fiberFinset P_X f]
  exact Finset.sum_le_sum fun i _ ↦ pmfSetProb_mono (topSubset_subset P_X _ _)

/-- Concrete counterexample at `ρ = 1`: on `Fin 3` with strictly positive `P_X = (1/2, 3/10, 1/5)`,
surjective `f = ![0, 0, 1] : Fin 3 → Fin 2`, and `l = 2 < 3`, the singleton `Λ = {1}` maximizes
`upperBoundObj P_X f 2 1` yet `Λ ∩ fiberFinset f 0 = {1}` is not a top-`1` subset of
`fiberFinset f 0 = {0, 1}`. -/
theorem not_forall_isLambdaMaximizer_isTopSubset_at_one :
    ∃ (P_X : PMF (Fin 3)) (f : Fin 3 → Fin 2) (l : ℕ) (Λ : Finset (Fin 3)),
      (∀ x, 0 < (P_X x).toReal) ∧ Function.Surjective f ∧ 1 ≤ l ∧ l < Fintype.card (Fin 3) ∧
        IsLambdaMaximizer P_X f l 1 Λ ∧
        ¬ IsTopSubset P_X (fiberFinset f 0) (Λ ∩ fiberFinset f 0).card (Λ ∩ fiberFinset f 0) := by
  refine ⟨erratumThreeElemPMF, erratumThreeElemMap, 2, {1}, erratumThreeElemPMF_pos,
    erratumThreeElemMap_surjective, by omega, by simp, isLambdaMaximizer_iff.mpr ⟨by simp, ?_⟩, ?_⟩
  · intro Λ' _
    refine (upperBoundObj_le_one_at_one Λ').trans ?_
    rw [upperBoundObj_eq, Fin.sum_univ_two, fiberFinset_erratumThreeElemMap_zero,
      fiberFinset_erratumThreeElemMap_one]
    have hs0 : ({0, 1} : Finset (Fin 3)) \ {1} = {0} := by decide
    have hs1 : ({2} : Finset (Fin 3)) \ {1} = {2} := by decide
    have hc : ({1} : Finset (Fin 3)).card = 1 := by decide
    rw [hs0, hs1, hc, show 2 - 1 = 1 by omega,
      topSubset_of_card_le (by simp : ({0} : Finset (Fin 3)).card ≤ 1),
      topSubset_of_card_le (by simp : ({2} : Finset (Fin 3)).card ≤ 1)]
    simp [erratumThreeElemPMF_toReal_zero, erratumThreeElemPMF_toReal_one,
      erratumThreeElemPMF_toReal_two]
    norm_num
  · rw [fiberFinset_erratumThreeElemMap_zero]
    have hinter : ({1} : Finset (Fin 3)) ∩ {0, 1} = {1} := by decide
    rw [hinter, isTopSubset_iff]
    rintro ⟨_, _, htop⟩
    have hle := htop 1 (by simp) 0 (by simp) (by simp)
    rw [erratumThreeElemPMF_toReal_zero, erratumThreeElemPMF_toReal_one] at hle
    norm_num at hle

end FiberTopMaximizers

/-! ### Binary residual fiber capacity and `ρ = 1` counterexample -/

section BinaryResidualCapacity

variable {X : Type*} [Fintype X]

/-- For a binary target `f : X → Fin 2`, strictly positive `P_X`, `l < Fintype.card X`, and
`0 ≤ ρ < 1`, every maximizer `Λ` of `upperBoundObj P_X f l ρ` leaves at least `l - Λ.card` elements
in each fiber complement `fiberFinset f i \ Λ`. -/
theorem IsLambdaMaximizer.sub_card_le_card_sdiff_fiberFinset [DecidableEq X] {P_X : PMF X}
    (hpos : ∀ x, 0 < (P_X x).toReal) {f : X → Fin 2} {l : ℕ} (hl : l < Fintype.card X)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) {Λ : Finset X}
    (hΛ : IsLambdaMaximizer P_X f l ρ Λ) (i : Fin 2) :
    l - Λ.card ≤ (fiberFinset f i \ Λ).card := by
  obtain ⟨_, hΛ_max⟩ := isLambdaMaximizer_iff.mp hΛ
  by_contra hlt
  push Not at hlt
  let j : Fin 2 := 1 - i
  have hij : j ≠ i := by fin_cases i <;> decide
  have hsum_univ : ∀ g : Fin 2 → ℕ, (∑ z : Fin 2, g z) = g i + g j := by
    intro g; fin_cases i
    · dsimp [j]; rw [Fin.sum_univ_two]
    · dsimp [j]; rw [Fin.sum_univ_two, add_comm]
  have hsum_real : ∀ g : Fin 2 → ℝ, (∑ z : Fin 2, g z) = g i + g j := by
    intro g; fin_cases i
    · dsimp [j]; rw [Fin.sum_univ_two]
    · dsimp [j]; rw [Fin.sum_univ_two, add_comm]
  let a : Fin 2 → ℕ := fun z ↦ (Λ ∩ fiberFinset f z).card
  have ha_le : ∀ z : Fin 2, a z ≤ (fiberFinset f z).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  have hcard_Λ : Λ.card = a i + a j := by
    rw [← sum_card_inter_fiberFinset f Λ, hsum_univ]
  have hsdiff_i : (fiberFinset f i \ Λ).card = (fiberFinset f i).card - a i := by
    rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := Λ)),
      Finset.sdiff_inter_self_right]
  have hn_sum : (fiberFinset f i).card + (fiberFinset f j).card = Fintype.card X := by
    rw [← sum_card_fiberFinset f, hsum_univ]
  have hni_le_l : (fiberFinset f i).card ≤ l := by
    have := ha_le i; omega
  have haj_lt : a j < l - (fiberFinset f i).card := by
    have := ha_le i; omega
  have hbj_lt_nj : l - (fiberFinset f i).card < (fiberFinset f j).card := by omega
  let b : Fin 2 → ℕ := fun z ↦ if z = i then a i else l - (fiberFinset f i).card
  have hb_i : b i = a i := by simp [b]
  have hb_j : b j = l - (fiberFinset f i).card := by simp [b, hij]
  have hb_le : ∀ z : Fin 2, b z ≤ (fiberFinset f z).card := by
    intro z; by_cases hzi : z = i
    · rw [hzi, hb_i]; exact ha_le i
    · have hzj : z = j := by fin_cases i <;> fin_cases z <;> simp_all [j]
      rw [hzj, hb_j]; exact hbj_lt_nj.le
  have hb_sum : (∑ z : Fin 2, b z) = a i + (l - (fiberFinset f i).card) := by
    rw [hsum_univ, hb_i, hb_j]
  have hb_card : (canonicalFiberUnion P_X f b).card ≤ l := by
    rw [card_canonicalFiberUnion hb_le, hb_sum]
    have := ha_le i; omega
  have hobj_a :=
    upperBoundObj_le_canonicalFiberUnion_self (P_X := P_X) (f := f) (l := l) hρ₀ hρ₁.le Λ
  rw [upperBoundObj_canonicalFiberUnion ha_le, sum_card_inter_fiberFinset f Λ, hsum_real] at hobj_a
  have hobj_b := upperBoundObj_canonicalFiberUnion (P_X := P_X) (f := f) (l := l) (ρ := ρ) hb_le
  rw [hb_sum, hsum_real, hb_i, hb_j] at hobj_b
  have hsat_i_a : fiberTopProb P_X f i (a i + (l - Λ.card)) = pmfSetProb P_X (fiberFinset f i) :=
    fiberTopProb_of_card_le (by omega)
  have hsat_i_b : fiberTopProb P_X f i (a i + (l - (a i + (l - (fiberFinset f i).card)))) =
      pmfSetProb P_X (fiberFinset f i) :=
    fiberTopProb_of_card_le (by have := ha_le i; omega)
  have heq_j_tot : l - (fiberFinset f i).card + (l - (a i + (l - (fiberFinset f i).card))) =
      a j + (l - Λ.card) := by
    have := ha_le i; omega
  have hstrict_j : fiberTopProb P_X f j (a j) <
      fiberTopProb P_X f j (l - (fiberFinset f i).card) :=
    fiberTopProb_strictMono_of_pos hpos haj_lt hbj_lt_nj.le
  have hstrict : upperBoundObj P_X f l ρ Λ <
      upperBoundObj P_X f l ρ (canonicalFiberUnion P_X f b) := by
    rw [hobj_b, hsat_i_b, heq_j_tot]
    rw [hsat_i_a] at hobj_a
    have hpos_rho : 0 < 1 - ρ := sub_pos.mpr hρ₁
    nlinarith
  exact not_lt_of_ge (hΛ_max _ hb_card) hstrict

/-- For a binary target `f : X → Fin 2`, strictly positive `P_X`, `l < Fintype.card X`, and every
`0 ≤ ρ ≤ 1` (including `ρ = 1`), there exists a canonical maximizer `Λ` satisfying both the
fiber-top identity and `l - Λ.card ≤ (fiberFinset f i \ Λ).card` for all `i : Fin 2`. -/
theorem exists_canonical_binary_isLambdaMaximizer [DecidableEq X] (P_X : PMF X)
    (hpos : ∀ x, 0 < (P_X x).toReal) (f : X → Fin 2) {l : ℕ} (hl : l < Fintype.card X)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ∃ Λ : Finset X, IsLambdaMaximizer P_X f l ρ Λ ∧
      (∀ i : Fin 2,
        Λ ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card) ∧
      (∀ i : Fin 2, l - Λ.card ≤ (fiberFinset f i \ Λ).card) := by
  rcases lt_or_eq_of_le hρ₁ with hlt | rfl
  · obtain ⟨Λ, hΛ, hinter, _⟩ := exists_isLambdaMaximizer_inter_eq_topSubset P_X f l hρ₀ hlt.le
    exact ⟨Λ, hΛ, hinter, hΛ.sub_card_le_card_sdiff_fiberFinset hpos hl hρ₀ hlt⟩
  · let ρSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hρSeq₀ : ∀ n, 0 ≤ ρSeq n := fun n ↦ by
      dsimp [ρSeq]
      have hge : (1 : ℝ) ≤ (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hge (by positivity)
      linarith
    have hρSeq₁ : ∀ n, ρSeq n < 1 := fun n ↦ by
      dsimp [ρSeq]
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hcanon : ∀ n : ℕ, ∃ Λ : Finset X, IsLambdaMaximizer P_X f l (ρSeq n) Λ ∧
        (∀ i : Fin 2,
          Λ ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card) ∧
        (∀ i : Fin 2, l - Λ.card ≤ (fiberFinset f i \ Λ).card) := fun n ↦ by
      obtain ⟨Λ, hΛ, hinter, _⟩ :=
        exists_isLambdaMaximizer_inter_eq_topSubset P_X f l (hρSeq₀ n) (hρSeq₁ n).le
      exact ⟨Λ, hΛ, hinter, hΛ.sub_card_le_card_sdiff_fiberFinset hpos hl (hρSeq₀ n) (hρSeq₁ n)⟩
    choose ΛSeq hmaxSeq hinterSeq hcapSeq using hcanon
    obtain ⟨Λ, hinf⟩ := Finite.exists_infinite_fiber ΛSeq
    obtain ⟨n₀, hn₀⟩ := hinf.nonempty
    have heq₀ : ΛSeq n₀ = Λ := hn₀
    have hcard₀ : Λ.card ≤ l := heq₀ ▸ (isLambdaMaximizer_iff.mp (hmaxSeq n₀)).1
    refine ⟨Λ, isLambdaMaximizer_iff.mpr ⟨hcard₀, fun Λ' hΛ' ↦ ?_⟩,
      heq₀ ▸ hinterSeq n₀, heq₀ ▸ hcapSeq n₀⟩
    by_contra hgt
    push Not at hgt
    let B : Finset X → ℝ := fun S ↦
      ∑ i : Fin 2, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ S) (l - S.card))
    have hB_nonneg : ∀ S, 0 ≤ B S :=
      fun S ↦ Finset.sum_nonneg fun _ _ ↦ pmfSetProb_nonneg P_X _
    let ε : ℝ := upperBoundObj P_X f l 1 Λ' - upperBoundObj P_X f l 1 Λ
    have hε : 0 < ε := sub_pos.mpr hgt
    obtain ⟨N, hN⟩ := exists_nat_gt ((B Λ' + B Λ + 1) / ε)
    have hex_gt : ∃ n, ΛSeq n = Λ ∧ N < n := by
      by_contra hall
      push Not at hall
      have hfin : (ΛSeq ⁻¹' {Λ}).Finite :=
        (Finset.finite_toSet (Finset.range (N + 1))).subset fun n hn ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hall n hn))
      exact (Set.infinite_coe_iff.mp hinf) hfin
    obtain ⟨n, hΛn, hn_gt⟩ := hex_gt
    have hle_n : upperBoundObj P_X f l (ρSeq n) Λ' ≤ upperBoundObj P_X f l (ρSeq n) Λ :=
      hΛn ▸ (isLambdaMaximizer_iff.mp (hmaxSeq n)).2 Λ' hΛ'
    have hexpr : ∀ S r, upperBoundObj P_X f l r S = pmfSetProb P_X S + r * B S :=
      fun S r ↦ upperBoundObj_eq P_X f l r S
    have hdiff : upperBoundObj P_X f l (ρSeq n) Λ' - upperBoundObj P_X f l (ρSeq n) Λ =
        ε - (1 / ((n : ℝ) + 2)) * (B Λ' - B Λ) := by
      dsimp [ε, ρSeq]
      rw [hexpr Λ' 1, hexpr Λ 1, hexpr Λ', hexpr Λ]
      ring
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hN_lt : (B Λ' + B Λ + 1) / ε < (n : ℝ) + 2 :=
      hN.trans (by exact_mod_cast Nat.lt_add_right 2 hn_gt)
    have hmul_lt : B Λ' + B Λ + 1 < ((n : ℝ) + 2) * ε := (div_lt_iff₀ hε).mp hN_lt
    have hsmall : (1 / ((n : ℝ) + 2)) * (B Λ' - B Λ) < ε := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hn_pos, mul_comm]
      linarith [hB_nonneg Λ', hB_nonneg Λ]
    linarith

/-- Concrete counterexample at `ρ = 1`: on `Fin 3` with strictly positive `P_X = (1/2, 3/10, 1/5)`,
surjective `f = ![0, 0, 1] : Fin 3 → Fin 2`, and `l = 2 < 3`, the empty set `Λ = ∅` is a fiber-top
maximizer of `upperBoundObj P_X f 2 1` yet violates `2 - Λ.card ≤ (fiberFinset f 1 \ Λ).card`. -/
theorem not_forall_binary_isLambdaMaximizer_sub_card_le_at_one :
    ∃ (P_X : PMF (Fin 3)) (f : Fin 3 → Fin 2) (l : ℕ) (Λ : Finset (Fin 3)),
      (∀ x, 0 < (P_X x).toReal) ∧ Function.Surjective f ∧ 1 ≤ l ∧ l < Fintype.card (Fin 3) ∧
        IsLambdaMaximizer P_X f l 1 Λ ∧
        (∀ i : Fin 2,
          Λ ∩ fiberFinset f i = topSubset P_X (fiberFinset f i) (Λ ∩ fiberFinset f i).card) ∧
        ¬ (l - Λ.card ≤ (fiberFinset f 1 \ Λ).card) := by
  refine ⟨erratumThreeElemPMF, erratumThreeElemMap, 2, ∅, erratumThreeElemPMF_pos,
    erratumThreeElemMap_surjective, by omega, by simp, isLambdaMaximizer_iff.mpr ⟨by simp, ?_⟩,
    ?_, ?_⟩
  · intro Λ' _
    refine (upperBoundObj_le_one_at_one Λ').trans ?_
    rw [upperBoundObj_eq, Fin.sum_univ_two, fiberFinset_erratumThreeElemMap_zero,
      fiberFinset_erratumThreeElemMap_one]
    simp only [Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero, pmfSetProb_empty, zero_add,
      one_mul]
    rw [topSubset_of_card_le (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2),
      topSubset_of_card_le (by decide : ({2} : Finset (Fin 3)).card ≤ 2)]
    have h01 : pmfSetProb erratumThreeElemPMF {0, 1} = 4 / 5 := by
      rw [pmfSetProb_insert_of_notMem (by simp), pmfSetProb_singleton,
        erratumThreeElemPMF_toReal_zero, erratumThreeElemPMF_toReal_one]
      norm_num
    rw [h01, pmfSetProb_singleton, erratumThreeElemPMF_toReal_two]
    norm_num
  · intro i; simp
  · rw [fiberFinset_erratumThreeElemMap_one]; simp

end BinaryResidualCapacity

/-! ### Endpoint slice monotonicity, minimum maximizer cardinality, and `ρ = 1` counterexample -/

section SliceTupleAndEndpoints

variable {X Z : Type*} [Fintype X] [Fintype Z]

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
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hΛ
  exact ⟨fun i ↦ (Λ ∩ fiberFinset f i).card, mem_fiberCardTuples_iff.mpr
    ⟨fun _ ↦ Finset.card_le_card Finset.inter_subset_right,
      (sum_card_inter_fiberFinset f Λ).trans hcard⟩⟩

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
    have hcard : Λ.card = m := (Finset.mem_powersetCard.mp hΛ).2
    let a : Z → ℕ := fun i ↦ (Λ ∩ fiberFinset f i).card
    have ha_le : ∀ i : Z, a i ≤ (fiberFinset f i).card :=
      fun _ ↦ Finset.card_le_card Finset.inter_subset_right
    have ha_sum : ∑ i : Z, a i = m := (sum_card_inter_fiberFinset f Λ).trans hcard
    have ha_mem : a ∈ fiberCardTuples f m := mem_fiberCardTuples_iff.mpr ⟨ha_le, ha_sum⟩
    have hobj :=
      upperBoundObj_le_canonicalFiberUnion_self (P_X := P_X) (f := f) (l := l) hρ₀ hρ₁ Λ
    rw [upperBoundObj_canonicalFiberUnion ha_le, ha_sum] at hobj
    exact hobj.trans (Finset.le_sup' (tupleSliceObj P_X f l ρ m) ha_mem)
  · rw [Finset.sup'_le_iff]
    intro a ha
    obtain ⟨ha_le, ha_sum⟩ := mem_fiberCardTuples_iff.mp ha
    have hcard : (canonicalFiberUnion P_X f a).card = m :=
      (card_canonicalFiberUnion ha_le).trans ha_sum
    have hobj := upperBoundObj_canonicalFiberUnion (P_X := P_X) (f := f) (l := l) (ρ := ρ) ha_le
    rw [ha_sum] at hobj
    exact hobj.symm.trans_le (upperBoundObj_le_cardSliceMax hcard)

/-- At `ρ = 0`, the slice maximum `cardSliceMax P_X f l 0 l'` for `l' ≤ Fintype.card X` equals
`pmfSetProb P_X (topUnivSubset P_X l')`. -/
theorem cardSliceMax_zero_rho_eq {P_X : PMF X} {f : X → Z} {l l' : ℕ}
    (hl' : l' ≤ Fintype.card X) :
    cardSliceMax P_X f l 0 l' = pmfSetProb P_X (topUnivSubset P_X l') := by
  refine le_antisymm ?_ ?_
  · rw [cardSliceMax_eq_sup' hl', Finset.sup'_le_iff]
    intro Λ hΛ
    rw [upperBoundObj_zero_rho]
    exact pmfSetProb_le_topUnivSubset hΛ
  · have hcard : (topUnivSubset P_X l').card = l' := card_topUnivSubset_of_le hl'
    simpa only [upperBoundObj_zero_rho] using
      upperBoundObj_le_cardSliceMax (f := f) (l := l) (ρ := 0) hcard

/-- When all point probabilities `(P_X x).toReal` are strictly positive, `cardSliceMax P_X f l 0`
is strictly increasing on `{0, ..., Fintype.card X}`. -/
theorem cardSliceMax_zero_rho_strictMono {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal)
    {f : X → Z} {l l'₁ l'₂ : ℕ} (hlt : l'₁ < l'₂) (hl'₂ : l'₂ ≤ Fintype.card X) :
    cardSliceMax P_X f l 0 l'₁ < cardSliceMax P_X f l 0 l'₂ := by
  rw [cardSliceMax_zero_rho_eq (hlt.le.trans hl'₂), cardSliceMax_zero_rho_eq hl'₂,
    topUnivSubset_def, topUnivSubset_def]
  refine pmfSetProb_strictMono_of_pos hpos (Finset.ssubset_iff_subset_ne.mpr
    ⟨topSubset_mono hlt.le, fun heq ↦ ?_⟩)
  have h1 := card_topUnivSubset_of_le (P_X := P_X) (hlt.le.trans hl'₂)
  have h2 := card_topUnivSubset_of_le (P_X := P_X) hl'₂
  rw [topUnivSubset_def] at h1 h2
  rw [heq] at h1; omega

/-- At `ρ = 1`, `cardSliceMax P_X f l 1` is antitone on `{0, ..., l}` whenever
`l ≤ Fintype.card X`. -/
theorem cardSliceMax_one_rho_antitone {P_X : PMF X} {f : X → Z} {l l'₁ l'₂ : ℕ}
    (hl : l ≤ Fintype.card X) (hle : l'₁ ≤ l'₂) (hl'₂ : l'₂ ≤ l) :
    cardSliceMax P_X f l 1 l'₂ ≤ cardSliceMax P_X f l 1 l'₁ := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep_le : l'₁ + k + 1 ≤ l := hl'₂
    refine le_trans ?_ (ih (by omega) (by omega))
    let m := l'₁ + k
    have hm1_le : m + 1 ≤ Fintype.card X := hstep_le.trans hl
    have hm_le : m ≤ Fintype.card X := by omega
    rw [show l'₁ + (k + 1) = m + 1 by omega,
      cardSliceMax_eq_sup'_fiberCardTuples zero_le_one le_rfl hm1_le,
      cardSliceMax_eq_sup'_fiberCardTuples zero_le_one le_rfl hm_le, Finset.sup'_le_iff]
    intro a ha
    obtain ⟨ha_le, ha_sum⟩ := mem_fiberCardTuples_iff.mp ha
    have hex_pos : ∃ i₀ : Z, 0 < a i₀ := by
      by_contra hall; push Not at hall
      have : ∑ i : Z, a i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex_pos
    let b : Z → ℕ := Function.update a i₀ (a i₀ - 1)
    have hb_mem : b ∈ fiberCardTuples f m := by
      refine mem_fiberCardTuples_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simp only [b, Function.update_self]; exact (Nat.sub_le _ _).trans (ha_le _)
        · simp only [b, Function.update_of_ne hi]; exact ha_le i
      · have hle_sum : a i₀ ≤ ∑ i : Z, a i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have herase : ∑ i ∈ Finset.univ.erase i₀, b i = ∑ i ∈ Finset.univ.erase i₀, a i :=
          Finset.sum_congr rfl fun i hi ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        have hsub : ∑ i ∈ Finset.univ.erase i₀, a i = ∑ i : Z, a i - a i₀ := by
          have h := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
          omega
        calc ∑ i : Z, b i
            = b i₀ + ∑ i ∈ Finset.univ.erase i₀, b i :=
              (Finset.add_sum_erase Finset.univ b (Finset.mem_univ i₀)).symm
          _ = (a i₀ - 1) + ∑ i ∈ Finset.univ.erase i₀, a i := by
              rw [show b i₀ = a i₀ - 1 from Function.update_self i₀ _ a, herase]
          _ = (a i₀ - 1) + (∑ i : Z, a i - a i₀) := by rw [hsub]
          _ = m := by omega
    refine le_trans ?_ (Finset.le_sup' (tupleSliceObj P_X f l 1 m) hb_mem)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [sub_self, zero_mul, zero_add, one_mul]
    by_cases hi : i = i₀
    · subst hi
      simp only [b, Function.update_self]
      exact fiberTopProb_mono (by omega)
    · simp only [b, Function.update_of_ne hi]
      exact fiberTopProb_mono (by omega)

/-- When all point probabilities `(P_X x).toReal` are strictly positive and `l ≤ Fintype.card X`,
every maximizer `Λ` at `ρ = 0` has cardinality `l`. -/
theorem IsLambdaMaximizer.card_eq_of_zero_rho {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal)
    {f : X → Z} {l : ℕ} (hl : l ≤ Fintype.card X) {Λ : Finset X}
    (hΛ : IsLambdaMaximizer P_X f l 0 Λ) : Λ.card = l := by
  obtain ⟨hcard_le, hmax⟩ := isLambdaMaximizer_iff.mp hΛ
  by_contra hne
  have hlt : Λ.card < l := lt_of_le_of_ne hcard_le hne
  have h1 : upperBoundObj P_X f l 0 Λ ≤ cardSliceMax P_X f l 0 Λ.card :=
    upperBoundObj_le_cardSliceMax rfl
  have h2 : cardSliceMax P_X f l 0 Λ.card < cardSliceMax P_X f l 0 l :=
    cardSliceMax_zero_rho_strictMono hpos hlt hl
  have h3 : cardSliceMax P_X f l 0 l = upperBoundObj P_X f l 0 (topUnivSubset P_X l) := by
    rw [cardSliceMax_zero_rho_eq hl, upperBoundObj_zero_rho]
  exact not_lt_of_ge (hmax (topUnivSubset P_X l) (card_topUnivSubset_of_le hl).le)
    (h1.trans_lt (h2.trans_eq h3))

private lemma isLambdaMaximizer_empty_at_one (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) : IsLambdaMaximizer P_X f l 1 ∅ := by
  refine isLambdaMaximizer_iff.mpr ⟨Nat.zero_le l, fun Λ' hΛ' ↦ ?_⟩
  have h1 : upperBoundObj P_X f l 1 Λ' ≤ cardSliceMax P_X f l 1 Λ'.card :=
    upperBoundObj_le_cardSliceMax rfl
  have h2 : cardSliceMax P_X f l 1 Λ'.card ≤ cardSliceMax P_X f l 1 0 :=
    cardSliceMax_one_rho_antitone hl (Nat.zero_le _) hΛ'
  have h0 : cardSliceMax P_X f l 1 0 = upperBoundObj P_X f l 1 ∅ := by
    rw [cardSliceMax_eq_sup' (Nat.zero_le _)]
    have hp : Finset.univ.powersetCard 0 = ({∅} : Finset (Finset X)) := by simp
    simp [hp]
  exact h1.trans (h2.trans_eq h0)

/-- Minimum cardinality `m ≤ l` attained among all maximizers `IsLambdaMaximizer P_X f l ρ Λ`. -/
noncomputable def minMaximizerCard (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ Λ : Finset X, Λ.card = m ∧ IsLambdaMaximizer P_X f l ρ Λ}

theorem minMaximizerCard_def (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) :
    minMaximizerCard P_X f l ρ =
      sInf {m : ℕ | ∃ Λ : Finset X, Λ.card = m ∧ IsLambdaMaximizer P_X f l ρ Λ} := by
  rfl

/-- There always exists a maximizer `Λ` of `upperBoundObj P_X f l ρ` with cardinality equal to
`minMaximizerCard P_X f l ρ`. -/
theorem exists_isLambdaMaximizer_card_eq_minMaximizerCard (P_X : PMF X) (f : X → Z) (l : ℕ)
    (ρ : ℝ) :
    ∃ Λ : Finset X, Λ.card = minMaximizerCard P_X f l ρ ∧ IsLambdaMaximizer P_X f l ρ Λ := by
  have hne : {m : ℕ | ∃ Λ : Finset X, Λ.card = m ∧ IsLambdaMaximizer P_X f l ρ Λ}.Nonempty := by
    obtain ⟨Λ, hΛ⟩ := exists_isLambdaMaximizer P_X f l ρ
    exact ⟨Λ.card, Λ, rfl, hΛ⟩
  exact Nat.sInf_mem hne

/-- Every maximizer `Λ` of `upperBoundObj P_X f l ρ` has cardinality at least
`minMaximizerCard P_X f l ρ`. -/
theorem minMaximizerCard_le_card_of_isLambdaMaximizer {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    {Λ : Finset X} (hΛ : IsLambdaMaximizer P_X f l ρ Λ) :
    minMaximizerCard P_X f l ρ ≤ Λ.card :=
  Nat.sInf_le ⟨Λ, rfl, hΛ⟩

private lemma exists_maximizer_card_iff_cardSliceMax_eq {P_X : PMF X} {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} {m : ℕ} (hm : m ≤ l) :
    (∃ Λ : Finset X, Λ.card = m ∧ IsLambdaMaximizer P_X f l ρ Λ) ↔
      cardSliceMax P_X f l ρ m = 1 - listPrivacyUpperBound P_X f l ρ := by
  constructor
  · rintro ⟨Λ, rfl, hΛ⟩
    rw [hΛ.listPrivacyUpperBound_eq, sub_sub_cancel]
    refine le_antisymm ?_ (upperBoundObj_le_cardSliceMax rfl)
    rw [cardSliceMax_eq_sup' (hm.trans hl), Finset.sup'_le_iff]
    intro Λ' hΛ'
    exact (isLambdaMaximizer_iff.mp hΛ).2 Λ' ((Finset.mem_powersetCard.mp hΛ').2.trans_le hm)
  · intro heq
    obtain ⟨Λ, hcard, hobj⟩ := exists_card_eq_achieves_cardSliceMax P_X f l ρ (hm.trans hl)
    refine ⟨Λ, hcard, isLambdaMaximizer_iff.mpr ⟨hcard.trans_le hm, fun Λ' hΛ' ↦ ?_⟩⟩
    rw [hobj, heq, one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax hl]
    exact (upperBoundObj_le_cardSliceMax rfl).trans
      (Finset.le_sup' (cardSliceMax P_X f l ρ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hΛ')))

/-- When all point probabilities `(P_X x).toReal` are strictly positive and `l ≤ Fintype.card X`,
`minMaximizerCard P_X f l 0 = l`. -/
theorem minMaximizerCard_zero {P_X : PMF X} (hpos : ∀ x, 0 < (P_X x).toReal) {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) :
    minMaximizerCard P_X f l 0 = l := by
  obtain ⟨Λ, hcard, hmax⟩ := exists_isLambdaMaximizer_card_eq_minMaximizerCard P_X f l 0
  exact hcard.symm.trans (hmax.card_eq_of_zero_rho hpos hl)

/-- For `l ≤ Fintype.card X`, `minMaximizerCard P_X f l 1 = 0`. -/
theorem minMaximizerCard_one (P_X : PMF X) (f : X → Z) {l : ℕ} (hl : l ≤ Fintype.card X) :
    minMaximizerCard P_X f l 1 = 0 :=
  Nat.eq_zero_of_le_zero
    (minMaximizerCard_le_card_of_isLambdaMaximizer (isLambdaMaximizer_empty_at_one P_X f hl))

end SliceTupleAndEndpoints

section ErratumThree

private noncomputable def unifFourPMF : PMF (Fin 4) :=
  ⟨fun _ ↦ ENNReal.ofReal (1 / 4), by
    have hsum : (∑ _ : Fin 4, ENNReal.ofReal (1 / 4)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [show (4 : ℕ) • ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) +
          ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) by ring]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact hsum ▸ hasSum_fintype _⟩

private lemma unifFourPMF_toReal (x : Fin 4) : (unifFourPMF x).toReal = 1 / 4 :=
  ENNReal.toReal_ofReal (by norm_num)

private lemma pmfSetProb_unifFourPMF (A : Finset (Fin 4)) :
    pmfSetProb unifFourPMF A = (A.card : ℝ) / 4 := by
  rw [pmfSetProb_def]
  simp only [unifFourPMF_toReal, Finset.sum_const, nsmul_eq_mul]
  ring

private def balancedFourMap : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private lemma fiberFinset_balancedFourMap_zero : fiberFinset balancedFourMap 0 = {0, 1} := by
  ext x; fin_cases x <;> simp [balancedFourMap]

private lemma fiberFinset_balancedFourMap_one : fiberFinset balancedFourMap 1 = {2, 3} := by
  ext x; fin_cases x <;> simp [balancedFourMap]

/-- Concrete counterexample at `ρ = 1`: on `Fin 4` with uniform `P_X`, surjective
`f = ![0, 0, 1, 1] : Fin 4 → Fin 2`, and `l = 3 < 4`, `Λ = {1, 2}` is a maximizer of cardinality
`2 > l - min_i |f⁻¹(i)| = 1`, and no subset `Λ'` can satisfy both
`∀ i, l - Λ'.card ≤ (fiberFinset f i \ Λ').card` and `Λ'.card ≤ l - min_i |f⁻¹(i)|`. -/
theorem not_forall_isLambdaMaximizer_card_le_sub_min_fiber_at_one :
    ∃ (P_X : PMF (Fin 4)) (f : Fin 4 → Fin 2) (l : ℕ) (Λ : Finset (Fin 4)),
      (∀ x, 0 < (P_X x).toReal) ∧ Function.Surjective f ∧ 1 ≤ l ∧ l < Fintype.card (Fin 4) ∧
        IsLambdaMaximizer P_X f l 1 Λ ∧
        ¬ (Λ.card ≤ l - Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (fiberFinset f i).card)) ∧
        ∀ Λ' : Finset (Fin 4),
          ¬ ((∀ i : Fin 2, l - Λ'.card ≤ (fiberFinset f i \ Λ').card) ∧
            Λ'.card ≤ l -
              Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (fiberFinset f i).card)) := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ (fiberFinset balancedFourMap i).card) = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (fun i : Fin 2 ↦ (fiberFinset balancedFourMap i).card)
        (Finset.mem_univ (0 : Fin 2))
      rw [fiberFinset_balancedFourMap_zero] at hle
      exact hle.trans (by decide)
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> dsimp
      · rw [fiberFinset_balancedFourMap_zero]; decide
      · rw [fiberFinset_balancedFourMap_one]; decide
  refine ⟨unifFourPMF, balancedFourMap, 3, {1, 2},
    fun x ↦ by rw [unifFourPMF_toReal]; norm_num,
    (fun i ↦ by
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩),
    by omega, by simp, isLambdaMaximizer_iff.mpr ⟨by decide, ?_⟩, ?_, ?_⟩
  · intro Λ' _
    refine (upperBoundObj_le_one_at_one Λ').trans ?_
    rw [upperBoundObj_eq, Fin.sum_univ_two, fiberFinset_balancedFourMap_zero,
      fiberFinset_balancedFourMap_one]
    have hs0 : ({0, 1} : Finset (Fin 4)) \ {1, 2} = {0} := by decide
    have hs1 : ({2, 3} : Finset (Fin 4)) \ {1, 2} = {3} := by decide
    have hc : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hs0, hs1, hc, show 3 - 2 = 1 by omega,
      topSubset_of_card_le (by decide : ({0} : Finset (Fin 4)).card ≤ 1),
      topSubset_of_card_le (by decide : ({3} : Finset (Fin 4)).card ≤ 1),
      pmfSetProb_unifFourPMF, pmfSetProb_unifFourPMF, pmfSetProb_unifFourPMF]
    have hc0 : ({0} : Finset (Fin 4)).card = 1 := by decide
    have hc3 : ({3} : Finset (Fin 4)).card = 1 := by decide
    rw [hc, hc0, hc3]; norm_num
  · rw [hinf]; decide
  · rintro Λ' ⟨hcap, hle⟩
    rw [hinf] at hle
    have h0 := hcap 0
    have h1 := hcap 1
    rw [fiberFinset_balancedFourMap_zero] at h0
    rw [fiberFinset_balancedFourMap_one] at h1
    have hsum := sum_card_inter_fiberFinset balancedFourMap Λ'
    rw [Fin.sum_univ_two, fiberFinset_balancedFourMap_zero, fiberFinset_balancedFourMap_one] at hsum
    have hs0 : (({0, 1} : Finset (Fin 4)) \ Λ').card =
        ({0, 1} : Finset (Fin 4)).card - (Λ' ∩ {0, 1}).card := by
      rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := Λ')),
        Finset.sdiff_inter_self_right]
    have hs1 : (({2, 3} : Finset (Fin 4)) \ Λ').card =
        ({2, 3} : Finset (Fin 4)).card - (Λ' ∩ {2, 3}).card := by
      rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := Λ')),
        Finset.sdiff_inter_self_right]
    have hc01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    have hc23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    omega

end ErratumThree

end Papers.arxiv_2307_05828
