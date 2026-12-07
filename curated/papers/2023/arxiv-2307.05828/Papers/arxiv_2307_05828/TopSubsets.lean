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

public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Top-Weight Finite Subsets and List-Privacy Upper-Bound Primitives

This module develops the combinatorial calculus of maximum-weight $t$-element subsets of a finite
set together with its specialization to discrete probability mass functions (`PMF X`) and the
converse optimization primitives for list $\rho$-privacy under function recoverability:

1. **Finite subset mass and preimage fibers**: real-valued subset probability `pmfSetProb P_X A`
   and finite preimage fibers `fiberFinset f i`, together with disjoint-union, set-difference,
   strict-monotonicity, and fiber-partition identities.
2. **Weighted top-$t$ subsets and ordered elements**: the top-$t$ weight predicate
   `IsTopWeightSubset` and its equivalence with sum maximization over `A.powersetCard t`, the
   canonical antitone rank equivalence `weightRankEquiv`, the nested canonical top-$t$ subset
   `topWeightSubset` and $0$-indexed $(k+1)$-th largest element `nthTopWeightElem`, chain and
   set-difference identities, and the two-fiber greedy maximization theorem
   `sum_le_two_fiber_topWeightSubset`.
3. **PMF specialization and list-privacy upper-bound primitives**: `IsTopSubset`, `topSubset`,
   `topUnivSubset`, `nthTopElem`, the parameterized objective `upperBoundObj`, maximizer predicate
   `IsLambdaMaximizer`, fixed-cardinality slice maxima `cardSliceMax`, and the upper-bound function
   `listPrivacyUpperBound`.

## Main declarations

* `Papers.arxiv_2307_05828.pmfSetProb`, `Papers.arxiv_2307_05828.pos_toReal_iff_ne_zero`,
  `fiberFinset`: real-valued finite-subset probability mass and preimage fibers.
* `IsTopWeightSubset`, `isTopWeightSubset_iff_max_sum`:
  top-$t$ subset predicate and its characterization via maximum weight sum over `A.powersetCard t`.
* `Papers.arxiv_2307_05828.weightRankEquiv`, `Papers.arxiv_2307_05828.topWeightSubset`,
  `nthTopWeightElem`, `sum_le_two_fiber_topWeightSubset`:
  canonical antitone rank ordering, nested top-$t$ subsets, ordered elements, and two-fiber greedy
  subset maximization.
* `Papers.arxiv_2307_05828.IsTopSubset`, `Papers.arxiv_2307_05828.topSubset`,
  `topUnivSubset`, `nthTopElem`: `PMF` specializations.
* `Papers.arxiv_2307_05828.upperBoundObj`, `Papers.arxiv_2307_05828.IsLambdaMaximizer`,
  `cardSliceMax`, `listPrivacyUpperBound`: converse objective,
  maximizers, cardinality-slice maxima, and the list-privacy upper bound.

## Source correspondence

* `an-pn-IT2024.tex`:
  - Preliminaries (`\label{sec:prelim}`): `pmfSetProb`, `pos_toReal_iff_ne_zero`, `fiberFinset`,
    `sum_card_fiberFinset`, `sum_pmfSetProb_fiberFinset`.
  - Top-$t$ subsets $[A]_t$, $L_t^* = [\mathcal{X}]_t$, and ordered elements $[A]^i$
    (`\label{sec:list_privacy}`, `\label{eq:claim}`): `IsTopWeightSubset`,
    `isTopWeightSubset_iff_max_sum`, `weightRankEquiv`, `topWeightSubset`, `nthTopWeightElem`,
    `IsTopSubset`, `topSubset`, `topUnivSubset`, `nthTopElem`.
  - Two-fiber MAP list maximization (`\label{thm:achiev}`, `\label{eq:claim1}`,
    `\label{eq:claim2}`): `sum_le_two_fiber_topWeightSubset`.
  - Converse objective, maximizer $\Lambda_\rho$, upper bound $\pi_u^{(l)}(\rho)$, and slice maxima
    $\alpha(\rho, l')$ (`\label{eq:l_rho}`, `\label{thm:list_priv_ub}`,
    `\label{eq:list_privacy_ub}`, `\label{lem:list_priv_ub}`, `\label{app:lemma-pf}`):
    `upperBoundObj`, `IsLambdaMaximizer`, `exists_isLambdaMaximizer`, `cardSliceMax`,
    `listPrivacyUpperBound`, `one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05828

/-! ### Finite subset probability mass and preimage fibers -/

section SubsetProbAndFibers

variable {X Z : Type*}

/-- Real-valued probability mass assigned to a finite subset `A` by `P_X : PMF X`, defined as
`∑ x ∈ A, (P_X x).toReal`. -/
noncomputable def pmfSetProb (P_X : PMF X) (A : Finset X) : ℝ := ∑ x ∈ A, (P_X x).toReal

theorem pmfSetProb_def (P_X : PMF X) (A : Finset X) :
    pmfSetProb P_X A = ∑ x ∈ A, (P_X x).toReal := by rfl

@[simp, grind =] theorem pmfSetProb_empty (P_X : PMF X) : pmfSetProb P_X ∅ = 0 := by
  simp [pmfSetProb]

@[simp, grind =] theorem pmfSetProb_singleton (P_X : PMF X) (x : X) :
    pmfSetProb P_X {x} = (P_X x).toReal := by simp [pmfSetProb]

@[simp, grind =] theorem pmfSetProb_univ [Fintype X] (P_X : PMF X) :
    pmfSetProb P_X Finset.univ = 1 := PMF.sum_toReal_eq_one P_X

/-- Finite subset probability mass is additive over disjoint unions. -/
theorem pmfSetProb_union_disjoint [DecidableEq X] {P_X : PMF X} {A B : Finset X}
    (h : Disjoint A B) :
    pmfSetProb P_X (A ∪ B) = pmfSetProb P_X A + pmfSetProb P_X B := Finset.sum_union h

/-- Finite subset probability mass of a set difference `A \ B` for `B ⊆ A`. -/
theorem pmfSetProb_sdiff [DecidableEq X] {P_X : PMF X} {A B : Finset X} (h : B ⊆ A) :
    pmfSetProb P_X (A \ B) = pmfSetProb P_X A - pmfSetProb P_X B := Finset.sum_sdiff_eq_sub h

/-- Inserting an element `x ∉ A` adds `(P_X x).toReal` to `pmfSetProb P_X A`. -/
theorem pmfSetProb_insert_of_notMem [DecidableEq X] {P_X : PMF X} {x : X} {A : Finset X}
    (hx : x ∉ A) :
    pmfSetProb P_X (insert x A) = (P_X x).toReal + pmfSetProb P_X A := Finset.sum_insert hx

/-- Every finite subset has nonnegative probability mass under `P_X`. -/
theorem pmfSetProb_nonneg (P_X : PMF X) (A : Finset X) : 0 ≤ pmfSetProb P_X A :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Finite subset probability mass is monotone with respect to subset inclusion. -/
theorem pmfSetProb_mono {P_X : PMF X} {A B : Finset X} (h : A ⊆ B) :
    pmfSetProb P_X A ≤ pmfSetProb P_X B := by
  classical exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Every finite subset has probability mass at most `1` under `P_X`. -/
theorem pmfSetProb_le_one (P_X : PMF X) (A : Finset X) : pmfSetProb P_X A ≤ 1 := by
  simpa [pmfSetProb] using PMF.sum_toReal_mul_le P_X A zero_le_one fun _ _ ↦ le_rfl

/-- When all point probabilities `(P_X x).toReal` are strictly positive, `pmfSetProb P_X` is
strictly monotone under strict subset inclusion. -/
theorem pmfSetProb_strictMono_of_pos {P_X : PMF X} {A B : Finset X}
    (hpos : ∀ x, 0 < (P_X x).toReal) (h : A ⊂ B) :
    pmfSetProb P_X A < pmfSetProb P_X B := by
  classical
  obtain ⟨x, hxB, hxA⟩ := Finset.exists_of_ssubset h
  have hlt : pmfSetProb P_X A < pmfSetProb P_X (insert x A) := by
    rw [pmfSetProb_insert_of_notMem hxA]; linarith [hpos x]
  exact hlt.trans_le (pmfSetProb_mono (Finset.insert_subset hxB h.subset))

/-- When all point probabilities `(P_X x).toReal` are strictly positive, every nonempty finite
subset has strictly positive probability mass. -/
theorem pmfSetProb_pos_of_nonempty {P_X : PMF X} {A : Finset X}
    (hpos : ∀ x, 0 < (P_X x).toReal) (hA : A.Nonempty) :
    0 < pmfSetProb P_X A := Finset.sum_pos (fun x _ ↦ hpos x) hA

/-- For any `P_X : PMF X` and `x : X`, the real point mass `(P_X x).toReal` is strictly positive if
and only if `P_X x ≠ 0`. -/
theorem pos_toReal_iff_ne_zero {P_X : PMF X} {x : X} : 0 < (P_X x).toReal ↔ P_X x ≠ 0 := by
  rw [ENNReal.toReal_pos_iff, pos_iff_ne_zero, lt_top_iff_ne_top]
  exact and_iff_left (P_X.apply_ne_top x)

/-- Finite preimage fiber `{x ∈ Finset.univ | f x = i}` of `f : X → Z` over `i : Z`. -/
noncomputable def fiberFinset [Fintype X] (f : X → Z) (i : Z) : Finset X := by
  classical exact Finset.univ.filter (fun x ↦ f x = i)

theorem fiberFinset_def [Fintype X] [DecidableEq Z] (f : X → Z) (i : Z) :
    fiberFinset f i = Finset.univ.filter (fun x ↦ f x = i) := by ext x; simp [fiberFinset]

@[simp, grind =] theorem mem_fiberFinset_iff [Fintype X] {f : X → Z} {i : Z} {x : X} :
    x ∈ fiberFinset f i ↔ f x = i := by simp [fiberFinset]

/-- Preimage fibers over distinct target elements are disjoint. -/
theorem disjoint_fiberFinset [Fintype X] {f : X → Z} {i j : Z} (hij : i ≠ j) :
    Disjoint (fiberFinset f i) (fiberFinset f j) :=
  Finset.disjoint_left.mpr fun _ hxi hxj ↦
    hij ((mem_fiberFinset_iff.mp hxi).symm.trans (mem_fiberFinset_iff.mp hxj))

/-- The disjoint union of all preimage fibers `fiberFinset f i` over a finite codomain `Z` covers
`Finset.univ`. -/
theorem biUnion_fiberFinset_eq_univ [Fintype X] [Fintype Z] [DecidableEq X] (f : X → Z) :
    Finset.univ.biUnion (fiberFinset f) = Finset.univ := by ext x; simp

/-- The cardinalities of the preimage fibers `fiberFinset f i` sum to `Fintype.card X`. -/
theorem sum_card_fiberFinset [Fintype X] [Fintype Z] (f : X → Z) :
    ∑ i : Z, (fiberFinset f i).card = Fintype.card X := by
  classical rw [← Finset.card_biUnion (fun _ _ _ _ hij ↦ disjoint_fiberFinset hij),
    biUnion_fiberFinset_eq_univ, Finset.card_univ]

/-- The `P_X`-masses of all preimage fibers `fiberFinset f i` sum to `1`. -/
theorem sum_pmfSetProb_fiberFinset [Fintype X] [Fintype Z] (P_X : PMF X) (f : X → Z) :
    ∑ i : Z, pmfSetProb P_X (fiberFinset f i) = 1 := by
  classical
  simp_rw [pmfSetProb_def]
  rw [← Finset.sum_biUnion (fun _ _ _ _ hij ↦ disjoint_fiberFinset hij),
    biUnion_fiberFinset_eq_univ, ← pmfSetProb_def, pmfSetProb_univ]

end SubsetProbAndFibers

/-! ### Weighted top-`t` subsets and ordered elements -/

section WeightedTopSubsets

variable {X : Type*}

/-- `IsTopWeightSubset w A t B` states that `B` is a `t`-element subset of `A` such that every
element inside `B` has `w`-weight at least that of every element of `A` outside `B`. -/
def IsTopWeightSubset (w : X → ℝ) (A : Finset X) (t : ℕ) (B : Finset X) : Prop :=
  B ⊆ A ∧ B.card = t ∧ ∀ x ∈ B, ∀ y ∈ A, y ∉ B → w y ≤ w x

theorem isTopWeightSubset_def (w : X → ℝ) (A : Finset X) (t : ℕ) (B : Finset X) :
    IsTopWeightSubset w A t B =
      (B ⊆ A ∧ B.card = t ∧ ∀ x ∈ B, ∀ y ∈ A, y ∉ B → w y ≤ w x) := by rfl

@[simp, grind =] theorem isTopWeightSubset_iff {w : X → ℝ} {A : Finset X} {t : ℕ} {B : Finset X} :
    IsTopWeightSubset w A t B ↔
      B ⊆ A ∧ B.card = t ∧ ∀ x ∈ B, ∀ y ∈ A, y ∉ B → w y ≤ w x := by rfl

/-- The empty set is a top-`0` weight subset of any finite set `A`. -/
theorem isTopWeightSubset_zero (w : X → ℝ) (A : Finset X) : IsTopWeightSubset w A 0 ∅ := by simp

/-- Every finite set `A` is a top-`A.card` weight subset of itself. -/
theorem isTopWeightSubset_card_self (w : X → ℝ) (A : Finset X) :
    IsTopWeightSubset w A A.card A :=
  ⟨Finset.Subset.rfl, rfl, fun _ _ _ hyA hynot ↦ (hynot hyA).elim⟩

private lemma isTopWeightSubset_of_max_sum {w : X → ℝ} {A B : Finset X} {t : ℕ}
    (hB : B ∈ A.powersetCard t) (hmax : ∀ C ∈ A.powersetCard t, ∑ x ∈ C, w x ≤ ∑ x ∈ B, w x) :
    IsTopWeightSubset w A t B := by
  classical
  obtain ⟨hBA, hBcard⟩ := Finset.mem_powersetCard.mp hB
  refine ⟨hBA, hBcard, fun x hx y hyA hyB ↦ ?_⟩
  let C : Finset X := insert y (B.erase x)
  have hy_erase : y ∉ B.erase x := fun h ↦ hyB (Finset.mem_of_mem_erase h)
  have hC_sub : C ⊆ A := Finset.insert_subset hyA ((Finset.erase_subset x B).trans hBA)
  have hC_card : C.card = t := by
    rw [Finset.card_insert_of_notMem hy_erase, Finset.card_erase_of_mem hx,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩), hBcard]
  have hle := hmax C (Finset.mem_powersetCard.mpr ⟨hC_sub, hC_card⟩)
  have hsumC : ∑ z ∈ C, w z = w y + ∑ z ∈ B.erase x, w z := Finset.sum_insert hy_erase
  have hsumB : ∑ z ∈ B, w z = w x + ∑ z ∈ B.erase x, w z := (Finset.add_sum_erase B w hx).symm
  linarith

private lemma sum_le_sum_of_isTopWeightSubset {w : X → ℝ} {A B C : Finset X} {t : ℕ}
    (hB : IsTopWeightSubset w A t B) (hCA : C ⊆ A) (hCcard : C.card = t) :
    ∑ x ∈ C, w x ≤ ∑ x ∈ B, w x := by
  classical
  obtain ⟨_, hBcard, htop⟩ := hB
  have hcard_sdiff : (C \ B).card = (B \ C).card := by
    have h1 := Finset.card_sdiff_add_card_inter C B
    have h2 := Finset.card_sdiff_add_card_inter B C
    have h3 : (C ∩ B).card = (B ∩ C).card := by rw [Finset.inter_comm]
    omega
  let e : ↥(C \ B) ≃ ↥(B \ C) := Finset.equivOfCardEq hcard_sdiff
  have hle_sdiff : ∑ y ∈ C \ B, w y ≤ ∑ x ∈ B \ C, w x := by
    have hC_coe : ∑ y ∈ C \ B, w y = ∑ y : ↥(C \ B), w y.1 := (Finset.sum_coe_sort (C \ B) w).symm
    have hB_coe : ∑ x ∈ B \ C, w x = ∑ x : ↥(B \ C), w x.1 := (Finset.sum_coe_sort (B \ C) w).symm
    rw [hC_coe, hB_coe, ← Equiv.sum_comp e (fun x : ↥(B \ C) ↦ w x.1)]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    obtain ⟨hyC, hyB⟩ := Finset.mem_sdiff.mp y.2
    exact htop (e y).1 (Finset.mem_sdiff.mp (e y).2).1 y.1 (hCA hyC) hyB
  have hC_split : ∑ x ∈ C, w x = ∑ x ∈ C \ B, w x + ∑ x ∈ C ∩ B, w x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter C B), Finset.sdiff_union_inter]
  have hB_split : ∑ x ∈ B, w x = ∑ x ∈ B \ C, w x + ∑ x ∈ B ∩ C, w x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B C), Finset.sdiff_union_inter]
  have hinter_eq : ∑ x ∈ C ∩ B, w x = ∑ x ∈ B ∩ C, w x := by rw [Finset.inter_comm]
  linarith

/-- For `t ≤ A.card`, `B` is a top-`t` weight subset of `A` if and only if `B` belongs to
`A.powersetCard t` and maximizes `∑ x ∈ C, w x` over all `C ∈ A.powersetCard t`. -/
theorem isTopWeightSubset_iff_max_sum {w : X → ℝ} {A B : Finset X} {t : ℕ} (ht : t ≤ A.card) :
    IsTopWeightSubset w A t B ↔
      B ∈ A.powersetCard t ∧ ∀ C ∈ A.powersetCard t, ∑ x ∈ C, w x ≤ ∑ x ∈ B, w x := by
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image (A.powersetCard t) (fun C ↦ ∑ x ∈ C, w x)
      (Finset.powersetCard_nonempty.mpr ht)
  have hM_top : IsTopWeightSubset w A t M := isTopWeightSubset_of_max_sum hM_mem hM_max
  refine ⟨fun hB ↦ ⟨Finset.mem_powersetCard.mpr ⟨hB.1, hB.2.1⟩, fun C hC ↦ ?_⟩,
    fun ⟨hB_mem, hB_max⟩ ↦ isTopWeightSubset_of_max_sum hB_mem hB_max⟩
  exact (hM_max C hC).trans (sum_le_sum_of_isTopWeightSubset hB hM_top.1 hM_top.2.1)

section FintypeWeight

variable [Fintype X]

/-- Canonical equivalence `Fin (Fintype.card X) ≃ X` enumerating a finite type `X` in nonincreasing
(`Antitone`) order of `w : X → ℝ`. -/
noncomputable def weightRankEquiv (w : X → ℝ) : Fin (Fintype.card X) ≃ X :=
  (Tuple.sortDesc (w ∘ (Fintype.equivFin X).symm)).trans (Fintype.equivFin X).symm

/-- Evaluating `w` along `weightRankEquiv w` is `Antitone`. -/
theorem weightRankEquiv_antitone (w : X → ℝ) : Antitone (w ∘ weightRankEquiv w) :=
  Tuple.antitone_sortDesc (w ∘ (Fintype.equivFin X).symm)

private noncomputable def subsetRankOrderEmb (w : X → ℝ) (A : Finset X) :
    Fin A.card ↪o Fin (Fintype.card X) :=
  (A.map (weightRankEquiv w).symm.toEmbedding).orderEmbOfFin (A.card_map _)

private noncomputable def subsetRankEmb (w : X → ℝ) (A : Finset X) : Fin A.card ↪ X :=
  (subsetRankOrderEmb w A).toEmbedding.trans (weightRankEquiv w).toEmbedding

private lemma map_univ_subsetRankEmb (w : X → ℝ) (A : Finset X) :
    Finset.univ.map (subsetRankEmb w A) = A := by
  rw [subsetRankEmb, ← Finset.map_map, subsetRankOrderEmb, Finset.map_orderEmbOfFin_univ,
    Finset.map_map]
  ext x; simp

private def finPrefix (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < t)

private lemma mem_finPrefix_iff {n t : ℕ} {i : Fin n} : i ∈ finPrefix n t ↔ (i : ℕ) < t := by
  simp [finPrefix]

private lemma card_finPrefix (n t : ℕ) : (finPrefix n t).card = min t n := by
  have heq : finPrefix n t =
      (Finset.range (min t n)).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (min_le_right t n)⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [mem_finPrefix_iff, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.1, lt_min hi i.2, Fin.ext rfl⟩,
      fun ⟨a, ha, hia⟩ ↦ hia ▸ lt_of_lt_of_le ha (min_le_left t n)⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Canonical nested top-`t` weight subset of `A : Finset X` with respect to `w : X → ℝ`, selecting
the first `min t A.card` elements of `A` along `weightRankEquiv w`. -/
noncomputable def topWeightSubset (w : X → ℝ) (A : Finset X) (t : ℕ) : Finset X :=
  (finPrefix A.card t).map (subsetRankEmb w A)

/-- Canonical `0`-indexed `(k + 1)`-th largest element of `A : Finset X` with respect to
`w : X → ℝ` along `weightRankEquiv w`, for `k < A.card`. -/
noncomputable def nthTopWeightElem (w : X → ℝ) (A : Finset X) (k : ℕ) (hk : k < A.card) : X :=
  subsetRankEmb w A ⟨k, hk⟩

@[simp, grind =] theorem topWeightSubset_zero (w : X → ℝ) (A : Finset X) :
    topWeightSubset w A 0 = ∅ := by ext x; simp [topWeightSubset, finPrefix]

@[simp, grind =] theorem card_topWeightSubset (w : X → ℝ) (A : Finset X) (t : ℕ) :
    (topWeightSubset w A t).card = min t A.card := by
  rw [topWeightSubset, Finset.card_map, card_finPrefix]

@[simp, grind =] theorem topWeightSubset_empty (w : X → ℝ) (t : ℕ) :
    topWeightSubset w ∅ t = ∅ := by
  rw [← Finset.card_eq_zero, card_topWeightSubset, Finset.card_empty, Nat.min_zero]

/-- When `A.card ≤ t`, `topWeightSubset w A t` returns all of `A`. -/
theorem topWeightSubset_of_card_le {w : X → ℝ} {A : Finset X} {t : ℕ} (ht : A.card ≤ t) :
    topWeightSubset w A t = A := by
  have hpref : finPrefix A.card t = Finset.univ := by ext i; simp [finPrefix, i.2.trans_le ht]
  rw [topWeightSubset, hpref, map_univ_subsetRankEmb]

@[simp] theorem topWeightSubset_min_card (w : X → ℝ) (A : Finset X) (t : ℕ) :
    topWeightSubset w A (min t A.card) = topWeightSubset w A t := by
  have hpref : finPrefix A.card (min t A.card) = finPrefix A.card t := by
    ext i
    simp only [finPrefix, Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff,
      and_iff_left i.2]
  rw [topWeightSubset, topWeightSubset, hpref]

/-- For `t ≤ A.card`, `topWeightSubset w A t` has cardinality `t`. -/
theorem card_topWeightSubset_of_le {w : X → ℝ} {A : Finset X} {t : ℕ} (ht : t ≤ A.card) :
    (topWeightSubset w A t).card = t := by rw [card_topWeightSubset, Nat.min_eq_left ht]

/-- `topWeightSubset w A t` is always a subset of `A`. -/
theorem topWeightSubset_subset (w : X → ℝ) (A : Finset X) (t : ℕ) : topWeightSubset w A t ⊆ A := by
  intro x hx
  rw [← map_univ_subsetRankEmb w A]
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map_of_mem _ (Finset.mem_univ i)

/-- `topWeightSubset w A` is monotone in the target size `t`. -/
theorem topWeightSubset_mono {w : X → ℝ} {A : Finset X} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    topWeightSubset w A t₁ ⊆ topWeightSubset w A t₂ := by
  refine Finset.map_subset_map.mpr fun i hi ↦ ?_
  rw [mem_finPrefix_iff] at hi ⊢
  exact lt_of_lt_of_le hi h

/-- The `k`-th ordered element `nthTopWeightElem w A k hk` belongs to `A`. -/
theorem nthTopWeightElem_mem (w : X → ℝ) (A : Finset X) (k : ℕ) (hk : k < A.card) :
    nthTopWeightElem w A k hk ∈ A := by
  have hmem : subsetRankEmb w A ⟨k, hk⟩ ∈ Finset.univ.map (subsetRankEmb w A) :=
    Finset.mem_map_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin A.card))
  rwa [map_univ_subsetRankEmb] at hmem

@[simp, grind =] theorem nthTopWeightElem_mem_topWeightSubset_iff {w : X → ℝ} {A : Finset X}
    {k t : ℕ} (hk : k < A.card) :
    nthTopWeightElem w A k hk ∈ topWeightSubset w A t ↔ k < t := by
  rw [nthTopWeightElem, topWeightSubset, Finset.mem_map', mem_finPrefix_iff]

/-- Weights of `nthTopWeightElem w A` are nonincreasing (`Antitone`) in the index `k`. -/
theorem nthTopWeightElem_antitone {w : X → ℝ} {A : Finset X} {i j : ℕ}
    {hi : i < A.card} {hj : j < A.card} (hij : i ≤ j) :
    w (nthTopWeightElem w A j hj) ≤ w (nthTopWeightElem w A i hi) :=
  weightRankEquiv_antitone w ((subsetRankOrderEmb w A).monotone (Fin.mk_le_mk.mpr hij))

/-- Inserting the `k`-th largest element of `A` into `topWeightSubset w A k` yields
`topWeightSubset w A (k + 1)`. -/
theorem insert_nthTopWeightElem_topWeightSubset [DecidableEq X] {w : X → ℝ} {A : Finset X}
    {k : ℕ} (hk : k < A.card) :
    insert (nthTopWeightElem w A k hk) (topWeightSubset w A k) = topWeightSubset w A (k + 1) := by
  have hpref : insert (⟨k, hk⟩ : Fin A.card) (finPrefix A.card k) = finPrefix A.card (k + 1) := by
    ext i; simp only [Finset.mem_insert, mem_finPrefix_iff, Fin.ext_iff]; omega
  calc
    insert (nthTopWeightElem w A k hk) (topWeightSubset w A k)
      = (insert ⟨k, hk⟩ (finPrefix A.card k)).map (subsetRankEmb w A) :=
        (Finset.map_insert (subsetRankEmb w A) ⟨k, hk⟩ (finPrefix A.card k)).symm
    _ = topWeightSubset w A (k + 1) := by rw [hpref, topWeightSubset]

/-- Removing the singleton `{nthTopWeightElem w A k hk}` from `topWeightSubset w A (k + 1)` yields
`topWeightSubset w A k`. -/
theorem sdiff_singleton_nthTopWeightElem_topWeightSubset [DecidableEq X] {w : X → ℝ}
    {A : Finset X} {k : ℕ} (hk : k < A.card) :
    topWeightSubset w A (k + 1) \ {nthTopWeightElem w A k hk} = topWeightSubset w A k := by
  rw [Finset.sdiff_singleton_eq_erase, ← insert_nthTopWeightElem_topWeightSubset hk,
    Finset.erase_insert (by simp)]

/-- Step recurrence for the weight sum over `topWeightSubset w A (k + 1)` when `k < A.card`. -/
theorem sum_topWeightSubset_succ {w : X → ℝ} {A : Finset X} {k : ℕ} (hk : k < A.card) :
    ∑ x ∈ topWeightSubset w A (k + 1), w x =
      ∑ x ∈ topWeightSubset w A k, w x + w (nthTopWeightElem w A k hk) := by
  classical rw [← insert_nthTopWeightElem_topWeightSubset hk, Finset.sum_insert (by simp), add_comm]

/-- For `t ≤ A.card`, `topWeightSubset w A t` satisfies `IsTopWeightSubset w A t`. -/
theorem isTopWeightSubset_topWeightSubset {w : X → ℝ} {A : Finset X} {t : ℕ} (ht : t ≤ A.card) :
    IsTopWeightSubset w A t (topWeightSubset w A t) := by
  refine ⟨topWeightSubset_subset w A t, card_topWeightSubset_of_le ht, fun x hx y hyA hy_not ↦ ?_⟩
  obtain ⟨i, hi_pref, rfl⟩ := Finset.mem_map.mp hx
  rw [← map_univ_subsetRankEmb w A] at hyA
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hyA
  rw [topWeightSubset, Finset.mem_map', mem_finPrefix_iff, not_lt] at hy_not
  rw [mem_finPrefix_iff] at hi_pref
  exact nthTopWeightElem_antitone (hi := i.2) (hj := j.2) (le_of_lt (lt_of_lt_of_le hi_pref hy_not))

/-- Every subset `B` satisfying `IsTopWeightSubset w A t B` has the same weight sum as the
canonical `topWeightSubset w A t`. -/
theorem sum_eq_sum_topWeightSubset_of_isTopWeightSubset {w : X → ℝ} {A B : Finset X} {t : ℕ}
    (hB : IsTopWeightSubset w A t B) :
    ∑ x ∈ B, w x = ∑ x ∈ topWeightSubset w A t, w x := by
  have ht : t ≤ A.card := hB.2.1 ▸ Finset.card_le_card hB.1
  obtain ⟨hB_mem, hB_max⟩ := (isTopWeightSubset_iff_max_sum ht).mp hB
  obtain ⟨htop_mem, htop_max⟩ :=
    (isTopWeightSubset_iff_max_sum ht).mp (isTopWeightSubset_topWeightSubset (w := w) ht)
  exact le_antisymm (htop_max B hB_mem) (hB_max _ htop_mem)

/-- Every `t`-element subset `C ∈ A.powersetCard t` has weight sum at most that of
`topWeightSubset w A t`. -/
theorem sum_le_sum_topWeightSubset {w : X → ℝ} {A C : Finset X} {t : ℕ}
    (hC : C ∈ A.powersetCard t) :
    ∑ x ∈ C, w x ≤ ∑ x ∈ topWeightSubset w A t, w x := by
  obtain ⟨hCA, hCcard⟩ := Finset.mem_powersetCard.mp hC
  have ht : t ≤ A.card := hCcard ▸ Finset.card_le_card hCA
  exact ((isTopWeightSubset_iff_max_sum ht).mp (isTopWeightSubset_topWeightSubset ht)).2 C hC

/-- Selecting the top `b` elements of `A \ topWeightSubset w A a` yields
`topWeightSubset w A (a + b) \ topWeightSubset w A a`. -/
theorem topWeightSubset_sdiff_self [DecidableEq X] (w : X → ℝ) (A : Finset X) (a b : ℕ) :
    topWeightSubset w (A \ topWeightSubset w A a) b =
      topWeightSubset w A (a + b) \ topWeightSubset w A a := by
  by_cases ha : A.card ≤ a
  · rw [topWeightSubset_of_card_le ha, topWeightSubset_of_card_le (ha.trans (Nat.le_add_right a b)),
      Finset.sdiff_self, topWeightSubset_empty]
  · push Not at ha
    let A' := A \ topWeightSubset w A a
    have hcard' : A'.card = A.card - a := by
      rw [Finset.card_sdiff_of_subset (topWeightSubset_subset w A a),
        card_topWeightSubset_of_le ha.le]
    have hshift_eq : ∀ j : Fin A'.card,
        subsetRankOrderEmb w A' j = subsetRankOrderEmb w A ⟨a + j.1, by omega⟩ := by
      have heq := Finset.orderEmbOfFin_unique
        (s := A'.map (weightRankEquiv w).symm.toEmbedding) (h := A'.card_map _)
        (f := fun j : Fin A'.card ↦ subsetRankOrderEmb w A ⟨a + j.1, by omega⟩)
        (fun j ↦ by
          let idx : Fin A.card := ⟨a + j.1, by omega⟩
          have hmemA : subsetRankEmb w A idx ∈ A := nthTopWeightElem_mem w A idx.1 idx.2
          have hnot : subsetRankEmb w A idx ∉ topWeightSubset w A a := by
            change nthTopWeightElem w A idx.1 idx.2 ∉ topWeightSubset w A a; simp [idx]
          have hmemA' : subsetRankEmb w A idx ∈ A' := Finset.mem_sdiff.mpr ⟨hmemA, hnot⟩
          simpa [subsetRankEmb] using
            Finset.mem_map_of_mem (weightRankEquiv w).symm.toEmbedding hmemA')
        (fun i j hij ↦ (subsetRankOrderEmb w A).strictMono (by
          rw [Fin.lt_def] at hij ⊢; dsimp only; omega))
      exact fun j ↦ (congrFun heq j).symm
    have hemb_eq : ∀ j : Fin A'.card,
        subsetRankEmb w A' j = subsetRankEmb w A ⟨a + j.1, by omega⟩ := fun j ↦
      congrArg (weightRankEquiv w) (hshift_eq j)
    ext x
    change x ∈ (finPrefix A'.card b).map (subsetRankEmb w A') ↔
      x ∈ (finPrefix A.card (a + b)).map (subsetRankEmb w A) \
        (finPrefix A.card a).map (subsetRankEmb w A)
    simp only [Finset.mem_sdiff, Finset.mem_map, mem_finPrefix_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hemb_eq j]
      refine ⟨⟨⟨a + j.1, by omega⟩, Nat.add_lt_add_left hj a, rfl⟩, ?_⟩
      rintro ⟨i, hi, hix⟩
      have hval : (i : ℕ) = a + j.1 := congrArg Fin.val ((subsetRankEmb w A).injective hix)
      omega
    · rintro ⟨⟨i, hi_ab, rfl⟩, hnot⟩
      have hai : a ≤ (i : ℕ) := by by_contra hlt; exact hnot ⟨i, lt_of_not_ge hlt, rfl⟩
      let j : Fin A'.card := ⟨(i : ℕ) - a, by omega⟩
      have hij : (⟨a + j.1, by omega⟩ : Fin A.card) = i := Fin.ext (by dsimp [j]; omega)
      exact ⟨j, by dsimp [j]; omega, (hemb_eq j).trans (congrArg _ hij)⟩

/-- Disjoint decomposition `topWeightSubset w A (a + b) = topWeightSubset w A a ∪
topWeightSubset w (A \ topWeightSubset w A a) b`. -/
theorem union_topWeightSubset_sdiff [DecidableEq X] (w : X → ℝ) (A : Finset X) (a b : ℕ) :
    topWeightSubset w A a ∪ topWeightSubset w (A \ topWeightSubset w A a) b =
      topWeightSubset w A (a + b) := by
  rw [topWeightSubset_sdiff_self, Finset.union_sdiff_of_subset (topWeightSubset_mono (by omega))]

/-- `topWeightSubset w A a` and `topWeightSubset w (A \ topWeightSubset w A a) b` are disjoint. -/
theorem disjoint_topWeightSubset_sdiff [DecidableEq X] (w : X → ℝ) (A : Finset X) (a b : ℕ) :
    Disjoint (topWeightSubset w A a) (topWeightSubset w (A \ topWeightSubset w A a) b) :=
  Disjoint.mono_right (topWeightSubset_subset w _ b) disjoint_sdiff_self_right

private lemma sum_topWeightSubset_add_sub_le (w : X → ℝ) (A : Finset X) {a : ℕ}
    (ha : a < A.card) (d : ℕ) (had : a + d ≤ A.card) :
    ∑ x ∈ topWeightSubset w A (a + d), w x - ∑ x ∈ topWeightSubset w A a, w x ≤
      (d : ℝ) * w (nthTopWeightElem w A a ha) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have had' : a + d < A.card := by omega
    have hstep := sum_topWeightSubset_succ (w := w) had'
    have hant : w (nthTopWeightElem w A (a + d) had') ≤ w (nthTopWeightElem w A a ha) :=
      nthTopWeightElem_antitone (Nat.le_add_right a d)
    have hih := ih (le_of_lt had')
    rw [show a + (d + 1) = a + d + 1 by omega, hstep]; push_cast; linarith

private lemma le_sum_topWeightSubset_add_sub (w : X → ℝ) (A : Finset X) (a : ℕ) {b : ℕ}
    (hb : b < A.card) (d : ℕ) (had : a + d ≤ b + 1) :
    (d : ℝ) * w (nthTopWeightElem w A b hb) ≤
      ∑ x ∈ topWeightSubset w A (a + d), w x - ∑ x ∈ topWeightSubset w A a, w x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have had_le_b : a + d ≤ b := by omega
    have had' : a + d < A.card := lt_of_le_of_lt had_le_b hb
    have hstep := sum_topWeightSubset_succ (w := w) had'
    have hant : w (nthTopWeightElem w A b hb) ≤ w (nthTopWeightElem w A (a + d) had') :=
      nthTopWeightElem_antitone had_le_b
    have hih := ih (by omega)
    rw [show a + (d + 1) = a + d + 1 by omega, hstep]; push_cast; linarith

private lemma two_fiber_exchange_step {A B : Finset X} {w : X → ℝ} {cA cB : ℝ}
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) {mA mB kA kB : ℕ}
    (hmA_le : mA ≤ A.card) (hkB_le : kB ≤ B.card) (hk_sum : kA + kB = mA + mB) (hlt : kA < mA)
    (hcr : ∀ (hmA : 0 < mA) (hmB : mB < B.card),
      cB * w (nthTopWeightElem w B mB hmB) ≤
        cA * w (nthTopWeightElem w A (mA - 1)
          (Nat.lt_of_lt_of_le (Nat.sub_lt hmA Nat.zero_lt_one) hmA_le))) :
    cA * ∑ x ∈ topWeightSubset w A kA, w x + cB * ∑ x ∈ topWeightSubset w B kB, w x ≤
      cA * ∑ x ∈ topWeightSubset w A mA, w x + cB * ∑ x ∈ topWeightSubset w B mB, w x := by
  let d := mA - kA
  have hmA_pos : 0 < mA := by omega
  have hmB_lt : mB < B.card := by omega
  have hkB_eq : kB = mB + d := by omega
  have hmA_eq : mA = kA + d := by omega
  have hmA_sub : mA - 1 < A.card :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hmA_pos Nat.zero_lt_one) hmA_le
  have hup : ∑ x ∈ topWeightSubset w B kB, w x - ∑ x ∈ topWeightSubset w B mB, w x ≤
      (d : ℝ) * w (nthTopWeightElem w B mB hmB_lt) := by
    rw [hkB_eq]; exact sum_topWeightSubset_add_sub_le w B hmB_lt d (hkB_eq ▸ hkB_le)
  have hlo : (d : ℝ) * w (nthTopWeightElem w A (mA - 1) hmA_sub) ≤
      ∑ x ∈ topWeightSubset w A mA, w x - ∑ x ∈ topWeightSubset w A kA, w x := by
    simpa only [← hmA_eq] using le_sum_topWeightSubset_add_sub w A kA hmA_sub d (by omega)
  linarith [mul_le_mul_of_nonneg_left (hcr hmA_pos hmB_lt) (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left hup hcB, mul_le_mul_of_nonneg_left hlo hcA]

/-- Two-fiber greedy maximization over `Finset.univ.powersetCard l`: when `Finset.univ` is
partitioned into disjoint finite subsets `A₀` and `A₁`, and sizes `m₀ ≤ A₀.card`, `m₁ ≤ A₁.card`
with `m₀ + m₁ = l` satisfy the two boundary exchange inequalities between `c₀ * w` on `A₀` and
`c₁ * w` on `A₁`, the union `topWeightSubset w A₀ m₀ ∪ topWeightSubset w A₁ m₁` has cardinality `l`
and maximizes `∑ x ∈ L, (if x ∈ A₀ then c₀ * w x else c₁ * w x)` over all `L` of cardinality `l`. -/
theorem sum_le_two_fiber_topWeightSubset [DecidableEq X]
    {A₀ A₁ : Finset X} (hdisj : Disjoint A₀ A₁) (huniv : A₀ ∪ A₁ = Finset.univ)
    {w : X → ℝ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    {m₀ m₁ l : ℕ} (hm₀_le : m₀ ≤ A₀.card) (hm₁_le : m₁ ≤ A₁.card) (hsum : m₀ + m₁ = l)
    (hcross₀ : ∀ (hm₁ : 0 < m₁) (hm₀ : m₀ < A₀.card),
      c₀ * w (nthTopWeightElem w A₀ m₀ hm₀) ≤
        c₁ * w (nthTopWeightElem w A₁ (m₁ - 1)
          (Nat.lt_of_lt_of_le (Nat.sub_lt hm₁ Nat.zero_lt_one) hm₁_le)))
    (hcross₁ : ∀ (hm₀ : 0 < m₀) (hm₁ : m₁ < A₁.card),
      c₁ * w (nthTopWeightElem w A₁ m₁ hm₁) ≤
        c₀ * w (nthTopWeightElem w A₀ (m₀ - 1)
          (Nat.lt_of_lt_of_le (Nat.sub_lt hm₀ Nat.zero_lt_one) hm₀_le))) :
    topWeightSubset w A₀ m₀ ∪ topWeightSubset w A₁ m₁ ∈ Finset.univ.powersetCard l ∧
      ∀ L ∈ Finset.univ.powersetCard l,
        ∑ x ∈ L, (if x ∈ A₀ then c₀ * w x else c₁ * w x) ≤
          c₀ * (∑ x ∈ topWeightSubset w A₀ m₀, w x) +
            c₁ * (∑ x ∈ topWeightSubset w A₁ m₁, w x) := by
  have hdisj_top : Disjoint (topWeightSubset w A₀ m₀) (topWeightSubset w A₁ m₁) :=
    hdisj.mono (topWeightSubset_subset w A₀ m₀) (topWeightSubset_subset w A₁ m₁)
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, fun L hL ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_top, card_topWeightSubset_of_le hm₀_le,
      card_topWeightSubset_of_le hm₁_le, hsum]
  · obtain ⟨_, hLcard⟩ := Finset.mem_powersetCard.mp hL
    let L₀ := L ∩ A₀
    let L₁ := L ∩ A₁
    have hdisj_L : Disjoint L₀ L₁ := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion_L : L₀ ∪ L₁ = L := by
      rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    have hk_sum : L₀.card + L₁.card = m₀ + m₁ := by
      rw [← Finset.card_union_of_disjoint hdisj_L, hunion_L, hLcard, hsum]
    have hL_split : ∑ x ∈ L, (if x ∈ A₀ then c₀ * w x else c₁ * w x) =
        c₀ * (∑ x ∈ L₀, w x) + c₁ * (∑ x ∈ L₁, w x) := by
      rw [← hunion_L, Finset.sum_union hdisj_L]
      have h₀ : ∑ x ∈ L₀, (if x ∈ A₀ then c₀ * w x else c₁ * w x) = c₀ * ∑ x ∈ L₀, w x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [(Finset.mem_inter.mp hx).2]
      have h₁ : ∑ x ∈ L₁, (if x ∈ A₀ then c₀ * w x else c₁ * w x) = c₁ * ∑ x ∈ L₁, w x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hx).2]
      rw [h₀, h₁]
    have hle₀ : c₀ * ∑ x ∈ L₀, w x ≤ c₀ * ∑ x ∈ topWeightSubset w A₀ L₀.card, w x :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_topWeightSubset (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩))
        hc₀
    have hle₁ : c₁ * ∑ x ∈ L₁, w x ≤ c₁ * ∑ x ∈ topWeightSubset w A₁ L₁.card, w x :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_topWeightSubset (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩))
        hc₁
    have hk₀_le : L₀.card ≤ A₀.card := Finset.card_le_card Finset.inter_subset_right
    have hk₁_le : L₁.card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_right
    suffices hopt : c₀ * ∑ x ∈ topWeightSubset w A₀ L₀.card, w x +
          c₁ * ∑ x ∈ topWeightSubset w A₁ L₁.card, w x ≤
        c₀ * ∑ x ∈ topWeightSubset w A₀ m₀, w x + c₁ * ∑ x ∈ topWeightSubset w A₁ m₁, w x by
      linarith [hL_split, hle₀, hle₁, hopt]
    rcases lt_trichotomy L₀.card m₀ with hlt | heq | hgt
    · exact two_fiber_exchange_step hc₀ hc₁ hm₀_le hk₁_le hk_sum hlt hcross₁
    · rw [heq, show L₁.card = m₁ by omega]
    · linarith [two_fiber_exchange_step (kA := L₁.card) hc₁ hc₀ hm₁_le hk₀_le
        (by omega) (by omega) hcross₀]

end FintypeWeight

end WeightedTopSubsets

/-! ### PMF specialization and list-privacy upper-bound primitives -/

section PMFTopSubsetsAndUpperBound

/-- `IsTopSubset P_X A t B` states that `B` is a `t`-element subset of `A` consisting of `t`
largest `(P_X ·).toReal`-probability elements of `A`. -/
def IsTopSubset {X : Type*} (P_X : PMF X) (A : Finset X) (t : ℕ) (B : Finset X) : Prop :=
  IsTopWeightSubset (fun x ↦ (P_X x).toReal) A t B

theorem isTopSubset_def {X : Type*} (P_X : PMF X) (A : Finset X) (t : ℕ) (B : Finset X) :
    IsTopSubset P_X A t B = IsTopWeightSubset (fun x ↦ (P_X x).toReal) A t B := by rfl

@[simp, grind =] theorem isTopSubset_iff {X : Type*} {P_X : PMF X} {A : Finset X} {t : ℕ}
    {B : Finset X} :
    IsTopSubset P_X A t B ↔
      B ⊆ A ∧ B.card = t ∧ ∀ x ∈ B, ∀ y ∈ A, y ∉ B → (P_X y).toReal ≤ (P_X x).toReal := by rfl

section FintypePMF

variable {X : Type*} [Fintype X]

/-- Canonical nested top-`t` probability subset `[A]_{min(t, |A|)}` of `A` under `P_X : PMF X`. -/
noncomputable def topSubset (P_X : PMF X) (A : Finset X) (t : ℕ) : Finset X :=
  topWeightSubset (fun x ↦ (P_X x).toReal) A t

theorem topSubset_def (P_X : PMF X) (A : Finset X) (t : ℕ) :
    topSubset P_X A t = topWeightSubset (fun x ↦ (P_X x).toReal) A t := by rfl

@[simp, grind =] theorem topSubset_zero (P_X : PMF X) (A : Finset X) : topSubset P_X A 0 = ∅ :=
  topWeightSubset_zero _ A

@[simp, grind =] theorem topSubset_empty (P_X : PMF X) (t : ℕ) : topSubset P_X ∅ t = ∅ :=
  topWeightSubset_empty _ t

@[simp, grind =] theorem card_topSubset (P_X : PMF X) (A : Finset X) (t : ℕ) :
    (topSubset P_X A t).card = min t A.card := card_topWeightSubset _ A t

/-- For `t ≤ A.card`, `topSubset P_X A t` has cardinality `t`. -/
theorem card_topSubset_of_le {P_X : PMF X} {A : Finset X} {t : ℕ} (ht : t ≤ A.card) :
    (topSubset P_X A t).card = t := card_topWeightSubset_of_le ht

/-- When `A.card ≤ t`, `topSubset P_X A t` equals `A`. -/
theorem topSubset_of_card_le {P_X : PMF X} {A : Finset X} {t : ℕ} (ht : A.card ≤ t) :
    topSubset P_X A t = A := topWeightSubset_of_card_le ht

@[simp] theorem topSubset_min_card (P_X : PMF X) (A : Finset X) (t : ℕ) :
    topSubset P_X A (min t A.card) = topSubset P_X A t := topWeightSubset_min_card _ A t

/-- `topSubset P_X A t` is a subset of `A`. -/
theorem topSubset_subset (P_X : PMF X) (A : Finset X) (t : ℕ) : topSubset P_X A t ⊆ A :=
  topWeightSubset_subset _ A t

/-- `topSubset P_X A` is monotone in `t`. -/
theorem topSubset_mono {P_X : PMF X} {A : Finset X} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    topSubset P_X A t₁ ⊆ topSubset P_X A t₂ := topWeightSubset_mono h

/-- For `t ≤ A.card`, `topSubset P_X A t` satisfies `IsTopSubset P_X A t`. -/
theorem isTopSubset_topSubset {P_X : PMF X} {A : Finset X} {t : ℕ} (ht : t ≤ A.card) :
    IsTopSubset P_X A t (topSubset P_X A t) := isTopWeightSubset_topWeightSubset ht

/-- Any subset `B` satisfying `IsTopSubset P_X A t B` has the same `P_X`-probability mass as
`topSubset P_X A t`. -/
theorem pmfSetProb_eq_of_isTopSubset {P_X : PMF X} {A B : Finset X} {t : ℕ}
    (hB : IsTopSubset P_X A t B) :
    pmfSetProb P_X B = pmfSetProb P_X (topSubset P_X A t) :=
  sum_eq_sum_topWeightSubset_of_isTopWeightSubset hB

/-- Every `t`-element subset `C ∈ A.powersetCard t` has `P_X`-probability mass at most
`pmfSetProb P_X (topSubset P_X A t)`. -/
theorem pmfSetProb_le_topSubset {P_X : PMF X} {A C : Finset X} {t : ℕ}
    (hC : C ∈ A.powersetCard t) :
    pmfSetProb P_X C ≤ pmfSetProb P_X (topSubset P_X A t) := sum_le_sum_topWeightSubset hC

/-- Set-difference chain identity for `topSubset`. -/
theorem topSubset_sdiff_self [DecidableEq X] (P_X : PMF X) (A : Finset X) (a b : ℕ) :
    topSubset P_X (A \ topSubset P_X A a) b = topSubset P_X A (a + b) \ topSubset P_X A a :=
  topWeightSubset_sdiff_self _ A a b

/-- Disjoint-union chain identity for `topSubset`. -/
theorem union_topSubset_sdiff [DecidableEq X] (P_X : PMF X) (A : Finset X) (a b : ℕ) :
    topSubset P_X A a ∪ topSubset P_X (A \ topSubset P_X A a) b = topSubset P_X A (a + b) :=
  union_topWeightSubset_sdiff _ A a b

/-- `topSubset P_X A a` and `topSubset P_X (A \ topSubset P_X A a) b` are disjoint. -/
theorem disjoint_topSubset_sdiff [DecidableEq X] (P_X : PMF X) (A : Finset X) (a b : ℕ) :
    Disjoint (topSubset P_X A a) (topSubset P_X (A \ topSubset P_X A a) b) :=
  disjoint_topWeightSubset_sdiff _ A a b

/-- Canonical subset $L_t^* = [\mathcal{X}]_{\min(t, |\mathcal{X}|)}$ of the
`min t (Fintype.card X)` largest `P_X`-probability elements in `Finset.univ`. -/
noncomputable def topUnivSubset (P_X : PMF X) (t : ℕ) : Finset X := topSubset P_X Finset.univ t

theorem topUnivSubset_def (P_X : PMF X) (t : ℕ) :
    topUnivSubset P_X t = topSubset P_X Finset.univ t := by rfl

@[simp, grind =] theorem topUnivSubset_zero (P_X : PMF X) : topUnivSubset P_X 0 = ∅ :=
  topSubset_zero P_X Finset.univ

@[simp, grind =] theorem card_topUnivSubset (P_X : PMF X) (t : ℕ) :
    (topUnivSubset P_X t).card = min t (Fintype.card X) := by
  rw [topUnivSubset, card_topSubset, Finset.card_univ]

/-- For `t ≤ Fintype.card X`, `topUnivSubset P_X t` has cardinality `t`. -/
theorem card_topUnivSubset_of_le {P_X : PMF X} {t : ℕ} (ht : t ≤ Fintype.card X) :
    (topUnivSubset P_X t).card = t := by rw [card_topUnivSubset, Nat.min_eq_left ht]

/-- For `t ≤ Fintype.card X`, `topUnivSubset P_X t` satisfies `IsTopSubset P_X Finset.univ t`. -/
theorem isTopSubset_topUnivSubset {P_X : PMF X} {t : ℕ} (ht : t ≤ Fintype.card X) :
    IsTopSubset P_X Finset.univ t (topUnivSubset P_X t) :=
  isTopSubset_topSubset (Finset.card_univ (α := X) ▸ ht)

/-- Every `t`-element subset `C ∈ Finset.univ.powersetCard t` has `P_X`-probability mass at most
`pmfSetProb P_X (topUnivSubset P_X t)`. -/
theorem pmfSetProb_le_topUnivSubset {P_X : PMF X} {C : Finset X} {t : ℕ}
    (hC : C ∈ Finset.univ.powersetCard t) :
    pmfSetProb P_X C ≤ pmfSetProb P_X (topUnivSubset P_X t) := pmfSetProb_le_topSubset hC

/-- Canonical `0`-indexed `(k + 1)`-th largest `P_X`-probability element of `A : Finset X`. -/
noncomputable def nthTopElem (P_X : PMF X) (A : Finset X) (k : ℕ) (hk : k < A.card) : X :=
  nthTopWeightElem (fun x ↦ (P_X x).toReal) A k hk

theorem nthTopElem_def (P_X : PMF X) (A : Finset X) (k : ℕ) (hk : k < A.card) :
    nthTopElem P_X A k hk = nthTopWeightElem (fun x ↦ (P_X x).toReal) A k hk := by rfl

/-- `nthTopElem P_X A k hk` belongs to `A`. -/
theorem nthTopElem_mem (P_X : PMF X) (A : Finset X) (k : ℕ) (hk : k < A.card) :
    nthTopElem P_X A k hk ∈ A := nthTopWeightElem_mem _ A k hk

@[simp, grind =] theorem nthTopElem_mem_topSubset_iff {P_X : PMF X} {A : Finset X} {k t : ℕ}
    (hk : k < A.card) :
    nthTopElem P_X A k hk ∈ topSubset P_X A t ↔ k < t :=
  nthTopWeightElem_mem_topWeightSubset_iff hk

/-- Point masses `(P_X (nthTopElem P_X A k hk)).toReal` are nonincreasing in `k`. -/
theorem nthTopElem_antitone {P_X : PMF X} {A : Finset X} {i j : ℕ}
    {hi : i < A.card} {hj : j < A.card} (hij : i ≤ j) :
    (P_X (nthTopElem P_X A j hj)).toReal ≤ (P_X (nthTopElem P_X A i hi)).toReal :=
  nthTopWeightElem_antitone (w := fun x ↦ (P_X x).toReal) hij

/-- Inserting `nthTopElem P_X A k hk` into `topSubset P_X A k` gives `topSubset P_X A (k + 1)`. -/
theorem insert_nthTopElem_topSubset [DecidableEq X] {P_X : PMF X} {A : Finset X} {k : ℕ}
    (hk : k < A.card) :
    insert (nthTopElem P_X A k hk) (topSubset P_X A k) = topSubset P_X A (k + 1) :=
  insert_nthTopWeightElem_topWeightSubset hk

/-- Removing `{nthTopElem P_X A k hk}` from `topSubset P_X A (k + 1)` gives `topSubset P_X A k`. -/
theorem sdiff_singleton_nthTopElem_topSubset [DecidableEq X] {P_X : PMF X} {A : Finset X} {k : ℕ}
    (hk : k < A.card) :
    topSubset P_X A (k + 1) \ {nthTopElem P_X A k hk} = topSubset P_X A k :=
  sdiff_singleton_nthTopWeightElem_topWeightSubset hk

/-- Step recurrence for `pmfSetProb P_X (topSubset P_X A (k + 1))` when `k < A.card`. -/
theorem pmfSetProb_topSubset_succ {P_X : PMF X} {A : Finset X} {k : ℕ} (hk : k < A.card) :
    pmfSetProb P_X (topSubset P_X A (k + 1)) =
      pmfSetProb P_X (topSubset P_X A k) + (P_X (nthTopElem P_X A k hk)).toReal :=
  sum_topWeightSubset_succ hk

end FintypePMF

section UpperBoundPrimitives

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Parameterized converse objective
`P_X(Λ) + ρ * ∑ i : Z, P_X([f⁻¹(i) \ Λ]_{min(l - |Λ|, |f⁻¹(i) \ Λ|)})` for candidate subsets
`Λ : Finset X`. -/
noncomputable def upperBoundObj (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) (Λ : Finset X) : ℝ := by
  classical
  exact pmfSetProb P_X Λ +
    ρ * ∑ i : Z, pmfSetProb P_X
      (topSubset P_X (fiberFinset f i \ Λ) (min (l - Λ.card) (fiberFinset f i \ Λ).card))

/-- Explicit evaluation formula for `upperBoundObj` retaining the explicit `min` in the top-subset
index under `[DecidableEq X]`. -/
theorem upperBoundObj_def [DecidableEq X] (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ)
    (Λ : Finset X) :
    upperBoundObj P_X f l ρ Λ = pmfSetProb P_X Λ + ρ * ∑ i : Z, pmfSetProb P_X
      (topSubset P_X (fiberFinset f i \ Λ) (min (l - Λ.card) (fiberFinset f i \ Λ).card)) := by
  unfold upperBoundObj; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsdiff :
      @SDiff.sdiff (Finset X) (@Finset.instSDiff X (Classical.decEq X)) (fiberFinset f i) Λ =
        fiberFinset f i \ Λ := by ext x; simp
  rw [hsdiff]

/-- Simplified evaluation formula for `upperBoundObj` under `[DecidableEq X]`, eliminating the
redundant `min` via `topSubset_min_card`. -/
theorem upperBoundObj_eq [DecidableEq X] (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ)
    (Λ : Finset X) :
    upperBoundObj P_X f l ρ Λ = pmfSetProb P_X Λ +
      ρ * ∑ i : Z, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) := by
  rw [upperBoundObj_def]; simp only [topSubset_min_card]

@[simp, grind =] theorem upperBoundObj_zero_rho (P_X : PMF X) (f : X → Z) (l : ℕ) (Λ : Finset X) :
    upperBoundObj P_X f l 0 Λ = pmfSetProb P_X Λ := by
  classical rw [upperBoundObj_eq, zero_mul, add_zero]

/-- When `Λ.card = l`, the residual fiber budget `l - Λ.card` vanishes and
`upperBoundObj P_X f l ρ Λ = pmfSetProb P_X Λ`. -/
theorem upperBoundObj_of_card_eq {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ} {Λ : Finset X}
    (hΛ : Λ.card = l) : upperBoundObj P_X f l ρ Λ = pmfSetProb P_X Λ := by
  classical rw [upperBoundObj_eq, hΛ, Nat.sub_self]; simp

/-- Predicate `IsLambdaMaximizer P_X f l ρ Λ` characterizing subsets `Λ : Finset X` with
`Λ.card ≤ l` that maximize `upperBoundObj P_X f l ρ` over `{Λ' : Finset X | Λ'.card ≤ l}`. -/
def IsLambdaMaximizer (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) (Λ : Finset X) : Prop :=
  Λ.card ≤ l ∧ ∀ Λ' : Finset X, Λ'.card ≤ l → upperBoundObj P_X f l ρ Λ' ≤ upperBoundObj P_X f l ρ Λ

theorem isLambdaMaximizer_def (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) (Λ : Finset X) :
    IsLambdaMaximizer P_X f l ρ Λ = (Λ.card ≤ l ∧
      ∀ Λ' : Finset X, Λ'.card ≤ l → upperBoundObj P_X f l ρ Λ' ≤ upperBoundObj P_X f l ρ Λ) := by
  rfl

@[simp, grind =] theorem isLambdaMaximizer_iff {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    {Λ : Finset X} :
    IsLambdaMaximizer P_X f l ρ Λ ↔ Λ.card ≤ l ∧
      ∀ Λ' : Finset X, Λ'.card ≤ l → upperBoundObj P_X f l ρ Λ' ≤ upperBoundObj P_X f l ρ Λ := by
  rfl

/-- At least one maximizer `Λ` satisfying `IsLambdaMaximizer P_X f l ρ Λ` always exists. -/
theorem exists_isLambdaMaximizer (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) :
    ∃ Λ : Finset X, IsLambdaMaximizer P_X f l ρ Λ := by
  classical
  let S : Finset (Finset X) := Finset.univ.filter (fun Λ : Finset X ↦ Λ.card ≤ l)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le l⟩⟩
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := Finset.exists_max_image S (upperBoundObj P_X f l ρ) hne
  exact ⟨Λ, (Finset.mem_filter.mp hΛ_mem).2,
    fun Λ' hΛ' ↦ hΛ_max Λ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΛ'⟩)⟩

/-- Fixed-cardinality slice maximum
`α(ρ, l') = sSup (upperBoundObj P_X f l ρ '' {Λ : Finset X | Λ.card = l'})`. -/
noncomputable def cardSliceMax (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) (l' : ℕ) : ℝ :=
  sSup (upperBoundObj P_X f l ρ '' {Λ : Finset X | Λ.card = l'})

theorem cardSliceMax_def (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) (l' : ℕ) :
    cardSliceMax P_X f l ρ l' =
      sSup (upperBoundObj P_X f l ρ '' {Λ : Finset X | Λ.card = l'}) := by rfl

/-- For `l' ≤ Fintype.card X`, `cardSliceMax P_X f l ρ l'` equals the finite supremum `Finset.sup'`
of `upperBoundObj P_X f l ρ` over `Finset.univ.powersetCard l'`. -/
theorem cardSliceMax_eq_sup' {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ} {l' : ℕ}
    (hl' : l' ≤ Fintype.card X) :
    cardSliceMax P_X f l ρ l' = (Finset.univ.powersetCard l').sup'
      (Finset.powersetCard_nonempty.mpr (Finset.card_univ (α := X) ▸ hl'))
      (upperBoundObj P_X f l ρ) := by
  have hset : {Λ : Finset X | Λ.card = l'} =
      ((Finset.univ.powersetCard l' : Finset (Finset X)) : Set (Finset X)) := by ext Λ; simp
  rw [cardSliceMax, hset, ← Finset.sup'_eq_csSup_image]

/-- For `l' ≤ Fintype.card X`, there exists a subset `Λ` of cardinality `l'` attaining
`cardSliceMax P_X f l ρ l'`. -/
theorem exists_card_eq_achieves_cardSliceMax (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) {l' : ℕ}
    (hl' : l' ≤ Fintype.card X) :
    ∃ Λ : Finset X, Λ.card = l' ∧ upperBoundObj P_X f l ρ Λ = cardSliceMax P_X f l ρ l' := by
  rw [cardSliceMax_eq_sup' hl']
  obtain ⟨Λ, hΛ_mem, hΛ_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.powersetCard_nonempty.mpr (Finset.card_univ (α := X) ▸ hl')) (upperBoundObj P_X f l ρ)
  exact ⟨Λ, (Finset.mem_powersetCard.mp hΛ_mem).2, hΛ_eq.symm⟩

/-- Every subset `Λ` with `Λ.card = l'` has objective value at most `cardSliceMax P_X f l ρ l'`. -/
theorem upperBoundObj_le_cardSliceMax {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ} {Λ : Finset X}
    {l' : ℕ} (hΛ : Λ.card = l') : upperBoundObj P_X f l ρ Λ ≤ cardSliceMax P_X f l ρ l' := by
  rw [cardSliceMax_eq_sup' (hΛ ▸ Λ.card_le_univ)]
  exact Finset.le_sup' (upperBoundObj P_X f l ρ)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Λ, hΛ⟩)

/-- For `l ≤ Fintype.card X`, the top cardinality slice `cardSliceMax P_X f l ρ l` is independent
of `ρ` and equals `pmfSetProb P_X (topUnivSubset P_X l)`. -/
theorem cardSliceMax_self_eq_pmfSetProb_topUnivSubset {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    (hl : l ≤ Fintype.card X) :
    cardSliceMax P_X f l ρ l = pmfSetProb P_X (topUnivSubset P_X l) := by
  refine le_antisymm ((cardSliceMax_eq_sup' hl).trans_le ((Finset.sup'_le_iff _ _).mpr fun Λ hΛ ↦
    (upperBoundObj_of_card_eq (Finset.mem_powersetCard.mp hΛ).2).trans_le
      (pmfSetProb_le_topUnivSubset hΛ))) ?_
  have hcard : (topUnivSubset P_X l).card = l := card_topUnivSubset_of_le hl
  exact (upperBoundObj_of_card_eq (f := f) (ρ := ρ) hcard).symm.trans_le
    (upperBoundObj_le_cardSliceMax hcard)

/-- Converse upper bound `π_u^(l)(ρ) = 1 - sSup (upperBoundObj P_X f l ρ '' {Λ | Λ.card ≤ l})` on
list `ρ`-privacy. -/
noncomputable def listPrivacyUpperBound (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) : ℝ :=
  1 - sSup (upperBoundObj P_X f l ρ '' {Λ : Finset X | Λ.card ≤ l})

theorem listPrivacyUpperBound_def (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) :
    listPrivacyUpperBound P_X f l ρ =
      1 - sSup (upperBoundObj P_X f l ρ '' {Λ : Finset X | Λ.card ≤ l}) := by rfl

/-- Evaluating `listPrivacyUpperBound P_X f l ρ` at any maximizer
`hΛ : IsLambdaMaximizer P_X f l ρ Λ` yields `1 - upperBoundObj P_X f l ρ Λ`. -/
theorem IsLambdaMaximizer.listPrivacyUpperBound_eq {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    {Λ : Finset X} (hΛ : IsLambdaMaximizer P_X f l ρ Λ) :
    listPrivacyUpperBound P_X f l ρ = 1 - upperBoundObj P_X f l ρ Λ := by
  have hgreatest : IsGreatest (upperBoundObj P_X f l ρ '' {Λ' : Finset X | Λ'.card ≤ l})
      (upperBoundObj P_X f l ρ Λ) :=
    ⟨⟨Λ, hΛ.1, rfl⟩, by rintro _ ⟨Λ', hΛ', rfl⟩; exact hΛ.2 Λ' hΛ'⟩
  rw [listPrivacyUpperBound, hgreatest.csSup_eq]

/-- Every candidate subset `Λ` with `Λ.card ≤ l` gives an upper bound
`listPrivacyUpperBound P_X f l ρ ≤ 1 - upperBoundObj P_X f l ρ Λ`. -/
theorem listPrivacyUpperBound_le_one_sub_upperBoundObj {P_X : PMF X} {f : X → Z} {l : ℕ} {ρ : ℝ}
    {Λ : Finset X} (hΛ : Λ.card ≤ l) :
    listPrivacyUpperBound P_X f l ρ ≤ 1 - upperBoundObj P_X f l ρ Λ := by
  obtain ⟨Λ_max, hmax⟩ := exists_isLambdaMaximizer P_X f l ρ
  rw [hmax.listPrivacyUpperBound_eq]; exact sub_le_sub_left (hmax.2 Λ hΛ) 1

/-- For `l ≤ Fintype.card X`, `1 - listPrivacyUpperBound P_X f l ρ` equals the maximum over
cardinality slices `0 ≤ l' ≤ l` (`Finset.range (l + 1)`) of `cardSliceMax P_X f l ρ l'`. -/
theorem one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax {P_X : PMF X} {f : X → Z} {l : ℕ}
    {ρ : ℝ} (hl : l ≤ Fintype.card X) :
    1 - listPrivacyUpperBound P_X f l ρ =
      (Finset.range (l + 1)).sup' Finset.nonempty_range_add_one (cardSliceMax P_X f l ρ) := by
  obtain ⟨Λ_max, hmax⟩ := exists_isLambdaMaximizer P_X f l ρ
  rw [hmax.listPrivacyUpperBound_eq, sub_sub_cancel]
  refine le_antisymm ((upperBoundObj_le_cardSliceMax rfl).trans (Finset.le_sup'
    (cardSliceMax P_X f l ρ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmax.1)))) ?_
  rw [Finset.sup'_le_iff]; intro l' hl'
  have hl'_le_l : l' ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl')
  obtain ⟨Λ, hΛ_card, hΛ_eq⟩ := exists_card_eq_achieves_cardSliceMax P_X f l ρ (hl'_le_l.trans hl)
  exact hΛ_eq ▸ hmax.2 Λ (hΛ_card ▸ hl'_le_l)

end UpperBoundPrimitives

end PMFTopSubsetsAndUpperBound

end Papers.arxiv_2307_05828
