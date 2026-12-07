module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Towards Weight Distribution-Aware Polar Codes", arXiv:2506.15467 (v1),
   https://arxiv.org/abs/2506.15467. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15467.PolarizationWeight
public import Papers.arxiv_2506_15467.WeightContribution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Code Design: Balancing Reliability and Weight Distribution

This module formalizes the RM-polar prefix construction, contribution-level flattening `flatenZs`,
Algorithm 2 (`enhanced5G`) with both literal and prose-repaired semantics, general degree-swap
weight-distribution theorems, and concrete witnesses from Rowshan and Drăgoi, "Towards Weight
Distribution-Aware Polar Codes" (`arXiv:2506.15467v1`, Section 5), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_15467.descRelLE`, `ascRelLE`, `monDescRelLE`: reliability orders on
  `Fin (2 ^ m)` and `Finset (Fin m)` with deterministic index tie-breaking.
* `Papers.arxiv_2506_15467.rmCoreSet`, `rmPolarLevel`, `rmPolarOrderedDegree`, `rmPolarPrefix`,
  `rmPolarSet`, `isDecreasingMonomialSet_of_rmCore_union_levelPrefix`,
  `isDecreasingMonomialSet_rmPolarSet`, `finrank_monomialCode_rmPolarSet`,
  `hammingMinDist_monomialCode_rmPolarSet`, `weightDistribution_hammingMinDist_rmPolarSet`,
  `rmPolarSet_minWeightCount_le`, `weightDistribution_rmPolarSet_le`: RM-polar prefix
  construction, general decreasingness proof for degree-`< r` unions with level prefixes, exact
  dimension and minimum distance, and greedy $|W_{w_{\min}}|$-minimality.
* `Papers.arxiv_2506_15467.flatenZs`, `flatenZsAlg`, `flatenZs_eq_flatenZsAlg`,
  `mem_flatenZs_iff`, `nodup_flatenZs`, `toFinset_flatenZs`, `length_flatenZs`,
  `pairwise_freedom_flatenZs`: level-ordered flattening of $\mathcal{Z}_s$ in descending
  reliability order, exact length $\binom{m}{s}$, bijection with $\mathcal{S}_{m-s}$, and
  invariance under Algorithm 1's trailing empty level.
* `Papers.arxiv_2506_15467.reliabilitySeq`, `polarInfoSeq`, `subchannelSetToMonomials`,
  `enhanced5GLiteral`, `flatenZsAscRel`, `enhanced5GProse`, `enhanced5GLiteralMonomials`,
  `enhanced5GProseMonomials`, `toFinset_polarInfoSeq_eq_of_cut`, `card_swap_degree`,
  `weightDistribution_swap_degree_nonempty`, `hammingMinDist_swap_degree_empty`: Algorithm 2
  (`enhanced5G`) in both literal and prose forms, threshold-cut slice characterization, cardinality
  preservation, exact $|W_{w_{\min}}|$ reduction, and $w_{\min}$-doubling.
* `Papers.arxiv_2506_15467.rmPolarSet_four_seven_pw_eq`, `example_four_seven_improvement`,
  `alg2_literal_vs_prose_discrepancy_six_23`: concrete $m = 4, K = 7$ RM-polar and code-design
  improvement witnesses, and a concrete $m = 6, K = 23$ counterexample under canonical
  $\mathrm{PW}$ showing the literal prefix bug in Algorithm 2.

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 5, RM-polar construction
  and prose specification (lines 1204–1207), and Algorithm 2 (`\label{alg:enhanced5G}`, lines
  1261–1297).

## Formalization Notes

* In Algorithm 2, line 8 (`\I \gets (\Q_K \setminus \Q_{w_{\min}}[1:\pi])
  \cup \overline{\Q}_{2w_{\min}}[1:\pi]`) removes the **prefix** $\Q_{w_{\min}}[1:\pi]$ of
  $\Q_{w_{\min}}$, which under `FlatenZs` (line 1291, `DESC Rel. order`) consists of the degree-$r$
  elements with **minimum** $|\lambda_f|$ and **maximum** reliability rather than the **maximum**
  $|\lambda_f|$ and **minimum** reliability stated in Section 5 prose (line 1206). Similarly, on
  $\overline{\Q}_{2w_{\min}}$, `FlatenZs` sorts each level in **descending** reliability order
  whereas line 1206 prose specifies **minimum** reliability (`flatenZsAscRel` in `enhanced5GProse`).
  At $m = 6, K = 23, r = 3, \pi_{\max} = 1$ with $\mathrm{PW}$ ($\beta = 2^{1/4}$), this removes
  $\{0, 1, 2\}$ (sub-channel `56`) while keeping $\{0, 1, 3\}$ (sub-channel `52`), breaking the
  decreasing monomial property, lowering total $\mathrm{PW}$ by $\beta^3 - \beta^2 > 0$, and
  raising the Eq. (1) minimum-weight freedom sum from `8` to `16`. Line 7 also omits cardinality
  bars and carries an unmatched `(`.
-/

@[expose] public section

noncomputable section

open Finset InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2506_15467

private lemma genZAllLevels_eq (m s : ℕ) :
    genZAllLevels m s = (List.range (s * (m - s) + 1)).map (genZStratum m s) := (rfl)

private lemma subchannelLevel_eq {m : ℕ} (L : Finset (Finset (Fin m))) :
    subchannelLevel L = L.image subchannelIndex := (rfl)

private lemma subchannelLevel_empty_eq (m : ℕ) :
    subchannelLevel (∅ : Finset (Finset (Fin m))) = ∅ := by
  rw [subchannelLevel_eq, Finset.image_empty]

/-! ### 1. Reliability orders on `Fin (2 ^ m)` and `Finset (Fin m)` -/

section ReliabilityOrders

/-- Descending reliability order on `Fin (2 ^ m)` with deterministic index tie-breaking. -/
def descRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) (i j : Fin (2 ^ m)) : Prop :=
  rel j < rel i ∨ (rel j = rel i ∧ i ≤ j)

/-- Definitional formula for `descRelLE`. -/
theorem descRelLE_def {m : ℕ} (rel : Fin (2 ^ m) → ℝ) (i j : Fin (2 ^ m)) :
    descRelLE rel i j = (rel j < rel i ∨ (rel j = rel i ∧ i ≤ j)) := (rfl)

/-- Equivalence characterizing `descRelLE`. -/
@[simp, grind =]
theorem descRelLE_iff {m : ℕ} {rel : Fin (2 ^ m) → ℝ} {i j : Fin (2 ^ m)} :
    descRelLE rel i j ↔ rel j < rel i ∨ (rel j = rel i ∧ i ≤ j) := (Iff.rfl)

/-- Ascending reliability order on `Fin (2 ^ m)` with deterministic index tie-breaking. -/
def ascRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) (i j : Fin (2 ^ m)) : Prop :=
  rel i < rel j ∨ (rel i = rel j ∧ i ≤ j)

/-- Definitional formula for `ascRelLE`. -/
theorem ascRelLE_def {m : ℕ} (rel : Fin (2 ^ m) → ℝ) (i j : Fin (2 ^ m)) :
    ascRelLE rel i j = (rel i < rel j ∨ (rel i = rel j ∧ i ≤ j)) := (rfl)

/-- Equivalence characterizing `ascRelLE`. -/
@[simp, grind =]
theorem ascRelLE_iff {m : ℕ} {rel : Fin (2 ^ m) → ℝ} {i j : Fin (2 ^ m)} :
    ascRelLE rel i j ↔ rel i < rel j ∨ (rel i = rel j ∧ i ≤ j) := (Iff.rfl)

/-- Pullback of `descRelLE rel` along `InformationTheory.subchannelIndex` on monomials. -/
def monDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) (f g : Finset (Fin m)) : Prop :=
  descRelLE rel (subchannelIndex f) (subchannelIndex g)

/-- Definitional formula for `monDescRelLE`. -/
theorem monDescRelLE_def {m : ℕ} (rel : Fin (2 ^ m) → ℝ) (f g : Finset (Fin m)) :
    monDescRelLE rel f g = descRelLE rel (subchannelIndex f) (subchannelIndex g) := (rfl)

/-- `descRelLE rel` is transitive. -/
instance instIsTransDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    IsTrans (Fin (2 ^ m)) (descRelLE rel) where
  trans _ _ _ hij hjk := by
    rcases hij with hij | ⟨hij_eq, hij_le⟩ <;> rcases hjk with hjk | ⟨hjk_eq, hjk_le⟩
    · exact Or.inl (lt_trans hjk hij)
    · exact Or.inl (hjk_eq ▸ hij)
    · exact Or.inl (hij_eq ▸ hjk)
    · exact Or.inr ⟨hjk_eq.trans hij_eq, le_trans hij_le hjk_le⟩

/-- `descRelLE rel` is antisymmetric. -/
instance instAntisymmDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    Std.Antisymm (descRelLE rel) where
  antisymm _ _ hij hji := by
    rcases hij with hij | ⟨hij_eq, hij_le⟩ <;> rcases hji with hji | ⟨hji_eq, hji_le⟩
    · exact False.elim (lt_asymm hij hji)
    · exact False.elim (ne_of_lt hij hji_eq.symm)
    · exact False.elim (ne_of_lt hji hij_eq.symm)
    · exact le_antisymm hij_le hji_le

/-- `descRelLE rel` is total. -/
instance instTotalDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    Std.Total (descRelLE rel) where
  total i j := by
    rcases lt_trichotomy (rel j) (rel i) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inr (Or.inl hgt)

/-- `ascRelLE rel` is transitive. -/
instance instIsTransAscRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    IsTrans (Fin (2 ^ m)) (ascRelLE rel) where
  trans _ _ _ hij hjk := by
    rcases hij with hij | ⟨hij_eq, hij_le⟩ <;> rcases hjk with hjk | ⟨hjk_eq, hjk_le⟩
    · exact Or.inl (lt_trans hij hjk)
    · exact Or.inl (hjk_eq ▸ hij)
    · exact Or.inl (hij_eq.symm ▸ hjk)
    · exact Or.inr ⟨hij_eq.trans hjk_eq, le_trans hij_le hjk_le⟩

/-- `ascRelLE rel` is antisymmetric. -/
instance instAntisymmAscRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    Std.Antisymm (ascRelLE rel) where
  antisymm _ _ hij hji := by
    rcases hij with hij | ⟨hij_eq, hij_le⟩ <;> rcases hji with hji | ⟨hji_eq, hji_le⟩
    · exact False.elim (lt_asymm hij hji)
    · exact False.elim (ne_of_lt hij hji_eq.symm)
    · exact False.elim (ne_of_lt hji hij_eq.symm)
    · exact le_antisymm hij_le hji_le

/-- `ascRelLE rel` is total. -/
instance instTotalAscRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    Std.Total (ascRelLE rel) where
  total i j := by
    rcases lt_trichotomy (rel i) (rel j) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inr (Or.inl hgt)

/-- `monDescRelLE rel` is transitive. -/
instance instIsTransMonDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    IsTrans (Finset (Fin m)) (monDescRelLE rel) where
  trans _ _ _ h1 h2 := (instIsTransDescRelLE rel).trans _ _ _ h1 h2

/-- `monDescRelLE rel` is antisymmetric. -/
instance instAntisymmMonDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    Std.Antisymm (monDescRelLE rel) where
  antisymm _ _ h1 h2 :=
    subchannelIndex_injective ((instAntisymmDescRelLE rel).antisymm _ _ h1 h2)

/-- `monDescRelLE rel` is total. -/
instance instTotalMonDescRelLE {m : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    Std.Total (monDescRelLE rel) where
  total f g := (instTotalDescRelLE rel).total (subchannelIndex f) (subchannelIndex g)

end ReliabilityOrders

/-! ### 2. RM-polar prefix construction and greedy optimality -/

section RMPolarPrefix

/-- Core Reed–Muller monomial set $\bigcup_{s=0}^{r-1} \mathcal{Z}_s(m)$ of degree `< r`. -/
def rmCoreSet (m r : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.range r).biUnion (degreeStratum m)

/-- Definitional formula for `rmCoreSet`. -/
theorem rmCoreSet_def (m r : ℕ) :
    rmCoreSet m r = (Finset.range r).biUnion (degreeStratum m) := (rfl)

/-- Membership criterion for `rmCoreSet`. -/
@[simp, grind =]
theorem mem_rmCoreSet_iff {m r : ℕ} {f : Finset (Fin m)} :
    f ∈ rmCoreSet m r ↔ f.card < r := by simp [rmCoreSet]

/-- Cardinality of `rmCoreSet m r` equals $\sum_{s < r} \binom{m}{s}$. -/
@[simp]
theorem card_rmCoreSet (m r : ℕ) :
    (rmCoreSet m r).card = ∑ s ∈ Finset.range r, Nat.choose m s := by
  rw [rmCoreSet_def, Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_degreeStratum hne)]
  exact Finset.sum_congr rfl fun s _ ↦ card_degreeStratum m s

/-- `rmCoreSet m r` is always a decreasing monomial set. -/
theorem isDecreasingMonomialSet_rmCoreSet (m r : ℕ) :
    IsDecreasingMonomialSet (rmCoreSet m r) := by
  intro f g hf hgf; rw [mem_rmCoreSet_iff] at hf ⊢
  exact lt_of_le_of_lt (monomialRelLE_card_le hgf) hf

/-- Contribution level `contribLevel m r d` ordered by descending reliability `rel`. -/
def rmPolarLevel (m r d : ℕ) (rel : Fin (2 ^ m) → ℝ) : List (Finset (Fin m)) :=
  @Finset.sort (Finset (Fin m)) (contribLevel m r d) (monDescRelLE rel) (Classical.decRel _)
    (instIsTransMonDescRelLE rel) (instAntisymmMonDescRelLE rel) (instTotalMonDescRelLE rel)

/-- Definitional formula for `rmPolarLevel`. -/
theorem rmPolarLevel_def (m r d : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    rmPolarLevel m r d rel =
      @Finset.sort (Finset (Fin m)) (contribLevel m r d) (monDescRelLE rel) (Classical.decRel _)
        (instIsTransMonDescRelLE rel) (instAntisymmMonDescRelLE rel)
        (instTotalMonDescRelLE rel) := (rfl)

/-- Membership criterion for `rmPolarLevel`. -/
@[simp, grind =]
theorem mem_rmPolarLevel_iff {m r d : ℕ} {rel : Fin (2 ^ m) → ℝ} {f : Finset (Fin m)} :
    f ∈ rmPolarLevel m r d rel ↔ f ∈ contribLevel m r d := by
  rw [rmPolarLevel_def, Finset.mem_sort]

/-- `rmPolarLevel m r d rel` has no duplicates. -/
theorem nodup_rmPolarLevel (m r d : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarLevel m r d rel).Nodup :=
  @Finset.sort_nodup _ (contribLevel m r d) (monDescRelLE rel) (Classical.decRel _)
    (instIsTransMonDescRelLE rel) (instAntisymmMonDescRelLE rel) (instTotalMonDescRelLE rel)

/-- Length of `rmPolarLevel m r d rel` equals `(contribLevel m r d).card`. -/
@[simp]
theorem length_rmPolarLevel (m r d : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarLevel m r d rel).length = (contribLevel m r d).card :=
  @Finset.length_sort _ (contribLevel m r d) (monDescRelLE rel) (Classical.decRel _)
    (instIsTransMonDescRelLE rel) (instAntisymmMonDescRelLE rel) (instTotalMonDescRelLE rel)

/-- All degree-`r` monomials ordered by ascending `monomialFreedom` and descending `rel`. -/
def rmPolarOrderedDegree (m r : ℕ) (rel : Fin (2 ^ m) → ℝ) : List (Finset (Fin m)) :=
  ((List.range (r * (m - r) + 1)).map fun d ↦ rmPolarLevel m r d rel).flatten

/-- Definitional formula for `rmPolarOrderedDegree`. -/
theorem rmPolarOrderedDegree_def (m r : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    rmPolarOrderedDegree m r rel =
      ((List.range (r * (m - r) + 1)).map fun d ↦ rmPolarLevel m r d rel).flatten := (rfl)

/-- Membership criterion for `rmPolarOrderedDegree`. -/
@[simp, grind =]
theorem mem_rmPolarOrderedDegree_iff {m r : ℕ} {rel : Fin (2 ^ m) → ℝ} {f : Finset (Fin m)} :
    f ∈ rmPolarOrderedDegree m r rel ↔ f ∈ degreeStratum m r := by
  rw [rmPolarOrderedDegree_def, List.mem_flatten]
  simp only [List.mem_map, List.mem_range]
  refine ⟨fun ⟨_, ⟨d, _, rfl⟩, hf⟩ ↦
      contribLevel_subset_degreeStratum m r d (mem_rmPolarLevel_iff.mp hf), fun hf ↦ ?_⟩
  rw [mem_degreeStratum_iff] at hf
  exact ⟨rmPolarLevel m r (monomialFreedom f) rel,
    ⟨monomialFreedom f, hf ▸ Nat.lt_succ_of_le (monomialFreedom_le f), rfl⟩,
    mem_rmPolarLevel_iff.mpr (mem_contribLevel_iff.mpr ⟨hf, rfl⟩)⟩

private lemma nodup_flatten_of_pairwise_disjoint {α : Type*} {L : List (List α)}
    (hnd : ∀ l ∈ L, l.Nodup)
    (hdisj : L.Pairwise fun l₁ l₂ ↦ ∀ x, x ∈ l₁ → x ∉ l₂) : L.flatten.Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.flatten_cons, List.nodup_append]; rw [List.pairwise_cons] at hdisj
    refine ⟨hnd a List.mem_cons_self,
      ih (fun l hl ↦ hnd l (List.mem_cons_of_mem a hl)) hdisj.2, ?_⟩
    intro x hxa y hyb hyx; subst hyx; rw [List.mem_flatten] at hyb
    rcases hyb with ⟨b, hbt, hxb⟩; exact (hdisj.1 b hbt x hxa) hxb

private lemma pairwise_lt_list_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_get]; intro i j hij; simpa using hij

/-- `rmPolarOrderedDegree m r rel` has no duplicates. -/
theorem nodup_rmPolarOrderedDegree (m r : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarOrderedDegree m r rel).Nodup := by
  rw [rmPolarOrderedDegree_def]
  refine nodup_flatten_of_pairwise_disjoint ?_ ?_
  · simp only [List.mem_map, forall_exists_index, and_imp]; rintro l d _ rfl
    exact nodup_rmPolarLevel m r d rel
  · rw [List.pairwise_map]
    refine (pairwise_lt_list_range _).imp fun {d₁ d₂} hlt f hf₁ hf₂ ↦ ?_
    rw [mem_rmPolarLevel_iff] at hf₁ hf₂
    exact Finset.disjoint_left.mp (disjoint_contribLevel (Nat.ne_of_lt hlt)) hf₁ hf₂

/-- Length of `rmPolarOrderedDegree m r rel` equals `Nat.choose m r`. -/
@[simp]
theorem length_rmPolarOrderedDegree (m r : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarOrderedDegree m r rel).length = Nat.choose m r := by
  have hperm : (rmPolarOrderedDegree m r rel).toFinset = degreeStratum m r := by ext f; simp
  rw [← List.toFinset_card_of_nodup (nodup_rmPolarOrderedDegree m r rel), hperm,
    card_degreeStratum]

/-- Prefix of `K - #(rmCoreSet m r)` degree-`r` monomials in ascending freedom, descending `rel`. -/
def rmPolarPrefix (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) : Finset (Finset (Fin m)) :=
  ((rmPolarOrderedDegree m r rel).take (K - (rmCoreSet m r).card)).toFinset

/-- Definitional formula for `rmPolarPrefix`. -/
theorem rmPolarPrefix_def (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    rmPolarPrefix m r K rel =
      ((rmPolarOrderedDegree m r rel).take (K - (rmCoreSet m r).card)).toFinset := (rfl)

/-- RM-polar monomial set `rmCoreSet m r ∪ rmPolarPrefix m r K rel` of target dimension `K`. -/
def rmPolarSet (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) : Finset (Finset (Fin m)) :=
  rmCoreSet m r ∪ rmPolarPrefix m r K rel

/-- Definitional formula for `rmPolarSet`. -/
theorem rmPolarSet_def (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    rmPolarSet m r K rel = rmCoreSet m r ∪ rmPolarPrefix m r K rel := (rfl)

/-- Every element of `rmPolarPrefix m r K rel` has degree `r`. -/
theorem rmPolarPrefix_subset_degreeStratum (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    rmPolarPrefix m r K rel ⊆ degreeStratum m r := by
  intro f hf; rw [rmPolarPrefix_def, List.mem_toFinset] at hf
  exact mem_rmPolarOrderedDegree_iff.mp (List.mem_of_mem_take hf)

/-- `rmCoreSet m r` is a subset of `rmPolarSet m r K rel`. -/
theorem rmCoreSet_subset_rmPolarSet (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    rmCoreSet m r ⊆ rmPolarSet m r K rel := Finset.subset_union_left

/-- `rmCoreSet m r` and `rmPolarPrefix m r K rel` are disjoint. -/
theorem disjoint_rmCoreSet_rmPolarPrefix (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    Disjoint (rmCoreSet m r) (rmPolarPrefix m r K rel) := by
  rw [Finset.disjoint_left]; intro f hf1 hf2
  have := mem_rmCoreSet_iff.mp hf1
  have := mem_degreeStratum_iff.mp (rmPolarPrefix_subset_degreeStratum m r K rel hf2); omega

/-- Exact cardinality of `rmPolarPrefix m r K rel` when `K ≤ #(rmCoreSet m r) + Nat.choose m r`. -/
theorem card_rmPolarPrefix {m r K : ℕ} (hK : K ≤ (rmCoreSet m r).card + Nat.choose m r)
    (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarPrefix m r K rel).card = K - (rmCoreSet m r).card := by
  have hnd : ((rmPolarOrderedDegree m r rel).take (K - (rmCoreSet m r).card)).Nodup :=
    (nodup_rmPolarOrderedDegree m r rel).take
  rw [rmPolarPrefix_def, List.toFinset_card_of_nodup hnd, List.length_take,
    length_rmPolarOrderedDegree]; omega

/-- Exact cardinality `#(rmPolarSet m r K rel) = K` when
`#(rmCoreSet m r) ≤ K ≤ #(rmCoreSet m r) + Nat.choose m r`. -/
theorem card_rmPolarSet {m r K : ℕ} (hlo : (rmCoreSet m r).card ≤ K)
    (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r) (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarSet m r K rel).card = K := by
  rw [rmPolarSet_def, Finset.card_union_of_disjoint (disjoint_rmCoreSet_rmPolarPrefix m r K rel),
    card_rmPolarPrefix hhi rel]; omega

/-- **General RM-polar level-prefix decreasingness theorem**: any union of all monomials of
degree `< r`, all degree-`r` monomials in levels `< dStar`, and **any** subset
`SLast ⊆ contribLevel m r dStar` is a decreasing monomial set. -/
theorem isDecreasingMonomialSet_of_rmCore_union_levelPrefix {m r dStar : ℕ}
    {SLast : Finset (Finset (Fin m))} (hS : SLast ⊆ contribLevel m r dStar) :
    IsDecreasingMonomialSet
      (rmCoreSet m r ∪ ((Finset.range dStar).biUnion (contribLevel m r) ∪ SLast)) := by
  intro f g hf hgf
  have hcard_le := monomialRelLE_card_le hgf
  have hf_le : f.card ≤ r := by
    simp only [Finset.mem_union, mem_rmCoreSet_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_contribLevel_iff] at hf
    rcases hf with hf | (⟨_, _, hfr, _⟩ | hf) <;> try omega
    exact (mem_contribLevel_iff.mp (hS hf)).1.le
  rcases Nat.lt_or_eq_of_le (hcard_le.trans hf_le) with hg_lt | hg_eq
  · exact Finset.mem_union_left _ (mem_rmCoreSet_iff.mpr hg_lt)
  · have hf_eq : f.card = r := le_antisymm hf_le (hg_eq ▸ hcard_le)
    have hf_d : monomialFreedom f ≤ dStar := by
      simp only [Finset.mem_union, mem_rmCoreSet_iff, Finset.mem_biUnion, Finset.mem_range,
        mem_contribLevel_iff] at hf
      rcases hf with hf | (⟨d, hd, _, hfd⟩ | hf) <;> try omega
      exact (mem_contribLevel_iff.mp (hS hf)).2.le
    by_cases hgf_eq : g = f
    · exact hgf_eq ▸ hf
    · have hfr_lt : monomialFreedom g < monomialFreedom f :=
        monomialFreedom_lt_of_monomialRelLE_of_card_eq_ne (hg_eq.trans hf_eq.symm) hgf hgf_eq
      refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      rw [Finset.mem_biUnion]
      exact ⟨monomialFreedom g, Finset.mem_range.mpr (lt_of_lt_of_le hfr_lt hf_d),
        mem_contribLevel_iff.mpr ⟨hg_eq, rfl⟩⟩

private lemma take_flatten_map_range {α : Type*} (f : ℕ → List α) (n t : ℕ) :
    ∃ k ≤ n, ∃ P : List α, P ⊆ f k ∧
      ((List.range n).map f).flatten.take t = ((List.range k).map f).flatten ++ P := by
  induction n with
  | zero => exact ⟨0, le_rfl, [], by simp, by simp⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append]
    by_cases hle : t ≤ ((List.range n).map f).flatten.length
    · obtain ⟨k, hk, P, hP, heq⟩ := ih
      exact ⟨k, Nat.le_succ_of_le hk, P, hP, (List.take_append_of_le_length hle).trans heq⟩
    · refine ⟨n, Nat.le_succ n, (f n).take (t - ((List.range n).map f).flatten.length),
        List.take_subset _ _, ?_⟩
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hle), List.flatten_singleton]

private lemma rmPolarPrefix_levelPrefix_eq (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    ∃ dStar : ℕ, ∃ SLast : Finset (Finset (Fin m)),
      SLast ⊆ contribLevel m r dStar ∧
      rmPolarPrefix m r K rel = (Finset.range dStar).biUnion (contribLevel m r) ∪ SLast := by
  obtain ⟨k, _, P, hPsub, htake⟩ :=
    take_flatten_map_range (fun d ↦ rmPolarLevel m r d rel)
      (r * (m - r) + 1) (K - (rmCoreSet m r).card)
  refine ⟨k, P.toFinset, fun g hg ↦
    mem_rmPolarLevel_iff.mp (hPsub (List.mem_toFinset.mp hg)), ?_⟩
  ext g
  simp only [rmPolarPrefix_def, rmPolarOrderedDegree_def, List.mem_toFinset, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_range, htake, List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (⟨l, ⟨d, hd, rfl⟩, hgd⟩ | hgP)
    · exact Or.inl ⟨d, List.mem_range.mp hd, mem_rmPolarLevel_iff.mp hgd⟩
    · exact Or.inr hgP
  · rintro (⟨d, hd, hgd⟩ | hgP)
    · exact Or.inl ⟨rmPolarLevel m r d rel, ⟨d, List.mem_range.mpr hd, rfl⟩,
        mem_rmPolarLevel_iff.mpr hgd⟩
    · exact Or.inr hgP

/-- `rmPolarSet m r K rel` is always a decreasing monomial set. -/
theorem isDecreasingMonomialSet_rmPolarSet (m r K : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    IsDecreasingMonomialSet (rmPolarSet m r K rel) := by
  obtain ⟨dStar, SLast, hS, hpre⟩ := rmPolarPrefix_levelPrefix_eq m r K rel
  rw [rmPolarSet_def, hpre]; exact isDecreasingMonomialSet_of_rmCore_union_levelPrefix hS

/-- Exact dimension `Module.finrank (ZMod 2) (monomialCode (rmPolarSet m r K rel)) = K`. -/
theorem finrank_monomialCode_rmPolarSet {m r K : ℕ} (hlo : (rmCoreSet m r).card ≤ K)
    (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r) (rel : Fin (2 ^ m) → ℝ) :
    Module.finrank (ZMod 2) (monomialCode (rmPolarSet m r K rel)) = K := by
  rw [finrank_monomialCode, card_rmPolarSet hlo hhi rel]

private lemma filter_card_eq_rmPolarSet {m r K : ℕ} (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarSet m r K rel).filter (·.card = r) = rmPolarPrefix m r K rel := by
  ext f; simp only [Finset.mem_filter, rmPolarSet_def, Finset.mem_union, mem_rmCoreSet_iff]
  refine ⟨fun ⟨hf, hcard⟩ ↦ hf.elim (fun hlt ↦ by omega) id, fun hf ↦ ?_⟩
  exact ⟨Or.inr hf, mem_degreeStratum_iff.mp (rmPolarPrefix_subset_degreeStratum m r K rel hf)⟩

private lemma sup_card_rmPolarSet {m r K : ℕ} (hlo : (rmCoreSet m r).card < K)
    (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r) (rel : Fin (2 ^ m) → ℝ) :
    (rmPolarSet m r K rel).sup Finset.card = r := by
  refine le_antisymm (Finset.sup_le fun f hf ↦ ?_) ?_
  · rw [rmPolarSet_def, Finset.mem_union, mem_rmCoreSet_iff] at hf
    rcases hf with hlt | hpre
    · exact hlt.le
    · exact (mem_degreeStratum_iff.mp (rmPolarPrefix_subset_degreeStratum m r K rel hpre)).le
  · have hpos : 0 < (rmPolarPrefix m r K rel).card := by rw [card_rmPolarPrefix hhi rel]; omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    have hf_card := mem_degreeStratum_iff.mp (rmPolarPrefix_subset_degreeStratum m r K rel hf)
    have hmem : f ∈ rmPolarSet m r K rel := by
      rw [rmPolarSet_def]; exact Finset.mem_union_right _ hf
    exact le_trans hf_card.symm.le (Finset.le_sup (f := Finset.card) hmem)

/-- Exact minimum Hamming distance `2 ^ (m - r)` for `monomialCode (rmPolarSet m r K rel)`. -/
theorem hammingMinDist_monomialCode_rmPolarSet {m r K : ℕ}
    (hlo : (rmCoreSet m r).card < K) (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r)
    (rel : Fin (2 ^ m) → ℝ) :
    Set.hammingMinDist
        (monomialCode (rmPolarSet m r K rel) : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (m - r) := by
  have hne : (rmPolarSet m r K rel).Nonempty := by
    rw [← Finset.card_pos, card_rmPolarSet hlo.le hhi rel]; omega
  rw [hammingMinDist_monomialCode hne (isDecreasingMonomialSet_rmPolarSet m r K rel),
    sup_card_rmPolarSet hlo hhi rel]

/-- Exact minimum-weight codeword count for `monomialCode (rmPolarSet m r K rel)`. -/
theorem weightDistribution_hammingMinDist_rmPolarSet {m r K : ℕ}
    (hlo : (rmCoreSet m r).card < K) (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r)
    (rel : Fin (2 ^ m) → ℝ) :
    (monomialCode (rmPolarSet m r K rel) :
        Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) =
      ∑ f ∈ rmPolarPrefix m r K rel, 2 ^ (r + monomialFreedom f) := by
  have h := weightDistribution_hammingMinDist_monomialCode
    (isDecreasingMonomialSet_rmPolarSet m r K rel)
  rwa [sup_card_rmPolarSet hlo hhi rel, filter_card_eq_rmPolarSet] at h

private lemma greedy_sum_le_of_forall_le {α : Type*} [DecidableEq α]
    {A B : Finset α} (hcard : A.card = B.card) (w : α → ℕ)
    (hle : ∀ a ∈ A, ∀ b ∈ B \ A, w a ≤ w b) :
    ∑ a ∈ A, w a ≤ ∑ b ∈ B, w b := by
  have hA : A = (A ∩ B) ∪ (A \ B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx2.2 hx1.2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx2.2 hx1.1
  conv_lhs => rw [hA, Finset.sum_union hdisjA]
  conv_rhs => rw [hB, Finset.sum_union hdisjB]
  refine Nat.add_le_add_left ?_ _
  have hdiff_card : (A \ B).card = (B \ A).card := by
    have ha := Finset.card_sdiff_add_card_inter A B
    have hb := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hb; omega
  by_cases hne : (B \ A).Nonempty
  · obtain ⟨b₀, hb₀, hb₀_min⟩ := Finset.exists_min_image (B \ A) w hne
    have h1 := Finset.sum_le_card_nsmul (A \ B) w (w b₀) fun a ha ↦
      hle a (Finset.mem_sdiff.mp ha).1 b₀ hb₀
    have h2 := Finset.card_nsmul_le_sum (B \ A) w (w b₀) fun b hb ↦ hb₀_min b hb
    rw [hdiff_card] at h1; exact le_trans h1 h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hneA : A \ B = ∅ := Finset.card_eq_zero.mp (by rw [hdiff_card, hne, Finset.card_empty])
    simp [hne, hneA]

/-- **Greedy $|W_{w_{\min}}|$-minimality of `rmPolarSet`**: among all monomial sets `J` of size
`K` containing `rmCoreSet m r` with maximum degree `r`, `rmPolarSet m r K rel` minimizes the
Eq. (1) minimum-weight freedom sum `∑ f ∈ J ∩ Z_r, 2 ^ (r + monomialFreedom f)`. -/
theorem rmPolarSet_minWeightCount_le {m r K : ℕ}
    (hlo : (rmCoreSet m r).card ≤ K) (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r)
    (rel : Fin (2 ^ m) → ℝ) {J : Finset (Finset (Fin m))}
    (hcore : rmCoreSet m r ⊆ J) (hcard : J.card = K) (hdeg : ∀ f ∈ J, f.card ≤ r) :
    ∑ f ∈ rmPolarPrefix m r K rel, 2 ^ (r + monomialFreedom f) ≤
      ∑ f ∈ J.filter (·.card = r), 2 ^ (r + monomialFreedom f) := by
  have hsplit : J = rmCoreSet m r ∪ J.filter (·.card = r) := by
    ext f; simp only [Finset.mem_union, mem_rmCoreSet_iff, Finset.mem_filter]
    refine ⟨fun hf ↦ ?_, fun hf ↦ hf.elim (fun h ↦ hcore (mem_rmCoreSet_iff.mpr h)) (·.1)⟩
    rcases Nat.lt_or_eq_of_le (hdeg f hf) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨hf, heq⟩
  have hdisj : Disjoint (rmCoreSet m r) (J.filter (·.card = r)) := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have := mem_rmCoreSet_iff.mp h1; have := (Finset.mem_filter.mp h2).2; omega
  have hJcard : (J.filter (·.card = r)).card = K - (rmCoreSet m r).card := by
    have hu := Finset.card_union_of_disjoint hdisj; rw [← hsplit, hcard] at hu; omega
  obtain ⟨dStar, SLast, hS, hpre⟩ := rmPolarPrefix_levelPrefix_eq m r K rel
  refine greedy_sum_le_of_forall_le ((card_rmPolarPrefix hhi rel).trans hJcard.symm)
    (fun f ↦ 2 ^ (r + monomialFreedom f)) fun a ha b hb ↦ ?_
  have ha_le : monomialFreedom a ≤ dStar := by
    rw [hpre, Finset.mem_union, Finset.mem_biUnion] at ha
    rcases ha with ⟨d, hd, had⟩ | haS
    · rw [Finset.mem_range] at hd; rw [(mem_contribLevel_iff.mp had).2]; omega
    · exact (mem_contribLevel_iff.mp (hS haS)).2.le
  have hb_ge : dStar ≤ monomialFreedom b := by
    rw [Finset.mem_sdiff] at hb
    have hb_card : b.card = r := (Finset.mem_filter.mp hb.1).2
    have hb_not : b ∉ rmPolarPrefix m r K rel := hb.2
    rw [hpre, Finset.mem_union, Finset.mem_biUnion, not_or] at hb_not
    by_contra hlt; apply hb_not.1
    exact ⟨monomialFreedom b, Finset.mem_range.mpr (by omega),
      mem_contribLevel_iff.mpr ⟨hb_card, rfl⟩⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (le_trans ha_le hb_ge) r)

/-- For any decreasing monomial set `J` of dimension `K` containing `rmCoreSet m r` with maximum
degree `r`, `monomialCode (rmPolarSet m r K rel)` has at most as many minimum-weight codewords
of weight `2 ^ (m - r)` as `monomialCode J`. -/
theorem weightDistribution_rmPolarSet_le {m r K : ℕ}
    (hlo : (rmCoreSet m r).card < K) (hhi : K ≤ (rmCoreSet m r).card + Nat.choose m r)
    (rel : Fin (2 ^ m) → ℝ) {J : Finset (Finset (Fin m))} (hdec : IsDecreasingMonomialSet J)
    (hcore : rmCoreSet m r ⊆ J) (hcard : J.card = K) (hsup : J.sup Finset.card = r) :
    (monomialCode (rmPolarSet m r K rel) :
        Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) ≤
      (monomialCode J : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) := by
  rw [weightDistribution_hammingMinDist_rmPolarSet hlo hhi rel]
  have hJ := weightDistribution_hammingMinDist_monomialCode hdec
  rw [hsup] at hJ; rw [hJ]
  exact rmPolarSet_minWeightCount_le hlo.le hhi rel hcore hcard fun f hf ↦
    hsup ▸ Finset.le_sup hf

end RMPolarPrefix

/-! ### 3. Level-ordered flattening `flatenZs` and Algorithm 1 invariance -/

section FlatenZs

/-- Flattening of degree-`s` sub-channel levels `0..s*(m-s)` ordered by ascending freedom
`|\lambda_f|` and descending reliability `rel` within each level (`FlatenZs` of Alg. 2). -/
def flatenZs (m s : ℕ) (rel : Fin (2 ^ m) → ℝ) : List (Fin (2 ^ m)) :=
  ((genZAllLevels m s).map fun L ↦
    @Finset.sort (Fin (2 ^ m)) (subchannelLevel L) (descRelLE rel) (Classical.decRel _)
      (instIsTransDescRelLE rel) (instAntisymmDescRelLE rel) (instTotalDescRelLE rel)).flatten

/-- Definitional formula for `flatenZs`. -/
theorem flatenZs_def (m s : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    flatenZs m s rel =
      ((genZAllLevels m s).map fun L ↦
        @Finset.sort (Fin (2 ^ m)) (subchannelLevel L) (descRelLE rel) (Classical.decRel _)
          (instIsTransDescRelLE rel) (instAntisymmDescRelLE rel)
          (instTotalDescRelLE rel)).flatten := (rfl)

/-- Variant of `flatenZs` applied to Algorithm 1's `genZAlgorithmLevels m s`. -/
def flatenZsAlg (m s : ℕ) (rel : Fin (2 ^ m) → ℝ) : List (Fin (2 ^ m)) :=
  ((genZAlgorithmLevels m s).map fun L ↦
    @Finset.sort (Fin (2 ^ m)) (subchannelLevel L) (descRelLE rel) (Classical.decRel _)
      (instIsTransDescRelLE rel) (instAntisymmDescRelLE rel) (instTotalDescRelLE rel)).flatten

/-- Definitional formula for `flatenZsAlg`. -/
theorem flatenZsAlg_def (m s : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    flatenZsAlg m s rel =
      ((genZAlgorithmLevels m s).map fun L ↦
        @Finset.sort (Fin (2 ^ m)) (subchannelLevel L) (descRelLE rel) (Classical.decRel _)
          (instIsTransDescRelLE rel) (instAntisymmDescRelLE rel)
          (instTotalDescRelLE rel)).flatten := (rfl)

/-- Algorithm 1's trailing empty level `∅` disappears after sorting and flattening, so
`flatenZs m s rel = flatenZsAlg m s rel`. -/
theorem flatenZs_eq_flatenZsAlg (m s : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    flatenZs m s rel = flatenZsAlg m s rel := by
  rw [flatenZsAlg_def, genZAlgorithmLevels_eq_append_empty, List.map_append, List.map_singleton,
    List.flatten_append, flatenZs_def, subchannelLevel_empty_eq]
  simp

/-- Membership criterion for `flatenZs m s rel` when `s ≤ m`. -/
theorem mem_flatenZs_iff {m s : ℕ} (hs : s ≤ m) (rel : Fin (2 ^ m) → ℝ) (i : Fin (2 ^ m)) :
    i ∈ flatenZs m s rel ↔ i ∈ weightSlice m (m - s) := by
  rw [flatenZs_def, genZAllLevels_eq, List.map_map, List.mem_flatten]
  simp only [List.mem_map, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨l, ⟨d, _, rfl⟩, hi⟩
    rw [Finset.mem_sort, mem_subchannelLevel_genZStratum_iff hs] at hi
    exact mem_weightSlice_iff.mpr hi.1
  · intro hi
    rw [mem_weightSlice_iff] at hi
    have hcard_c : (Finset.univ \ natToMonomial i).card = s := by
      have hle : (natToMonomial i).card ≤ m := by simpa using Finset.card_le_univ (natToMonomial i)
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hi]; omega
    refine ⟨_, ⟨monomialFreedom (Finset.univ \ natToMonomial i),
      hcard_c ▸ Nat.lt_succ_of_le (monomialFreedom_le _), rfl⟩, ?_⟩
    rw [Finset.mem_sort, mem_subchannelLevel_genZStratum_iff hs]; exact ⟨hi, rfl⟩

/-- `flatenZs m s rel` has no duplicate sub-channel indices when `s ≤ m`. -/
theorem nodup_flatenZs {m s : ℕ} (hs : s ≤ m) (rel : Fin (2 ^ m) → ℝ) :
    (flatenZs m s rel).Nodup := by
  rw [flatenZs_def, genZAllLevels_eq, List.map_map]
  refine nodup_flatten_of_pairwise_disjoint ?_ ?_
  · simp only [List.mem_map, forall_exists_index, and_imp]; rintro l d _ rfl
    exact @Finset.sort_nodup _ (subchannelLevel (genZStratum m s d)) (descRelLE rel)
      (Classical.decRel _) (instIsTransDescRelLE rel) (instAntisymmDescRelLE rel)
      (instTotalDescRelLE rel)
  · rw [List.pairwise_map]
    refine (pairwise_lt_list_range _).imp fun {d₁ d₂} hlt i hi₁ hi₂ ↦ ?_
    rw [Function.comp_apply, Finset.mem_sort, mem_subchannelLevel_genZStratum_iff hs] at hi₁ hi₂
    omega

/-- `toFinset` of `flatenZs m s rel` equals `weightSlice m (m - s)` for `s ≤ m`. -/
@[simp]
theorem toFinset_flatenZs {m s : ℕ} (hs : s ≤ m) (rel : Fin (2 ^ m) → ℝ) :
    (flatenZs m s rel).toFinset = weightSlice m (m - s) := by
  ext i; rw [List.mem_toFinset, mem_flatenZs_iff hs]

/-- Length of `flatenZs m s rel` equals `Nat.choose m s` for `s ≤ m`. -/
@[simp]
theorem length_flatenZs {m s : ℕ} (hs : s ≤ m) (rel : Fin (2 ^ m) → ℝ) :
    (flatenZs m s rel).length = Nat.choose m s := by
  rw [← List.toFinset_card_of_nodup (nodup_flatenZs hs rel), toFinset_flatenZs hs rel,
    card_weightSlice, Nat.choose_symm hs]

private lemma pairwise_flatten_map_range {α : Type*} (f : ℕ → List α) (n : ℕ) (key : α → ℕ)
    (hExact : ∀ d, ∀ x ∈ f d, key x = d) :
    ((List.range n).map f).flatten.Pairwise (fun a b ↦ key a ≤ key b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.pairwise_append]
    refine ⟨ih, List.pairwise_iff_get.mpr fun i j _ ↦ ?_, fun a ha c hc ↦ ?_⟩
    · rw [hExact n _ (List.get_mem _ i), hExact n _ (List.get_mem _ j)]
    · rw [List.mem_flatten] at ha; rcases ha with ⟨l, hl, hal⟩
      rw [List.mem_map] at hl; rcases hl with ⟨d, hd, rfl⟩
      rw [hExact d a hal, hExact n c hc]; exact (List.mem_range.mp hd).le

/-- `flatenZs m s rel` orders sub-channels in non-decreasing monomial freedom order
$|\lambda_f|$. -/
theorem pairwise_freedom_flatenZs {m s : ℕ} (hs : s ≤ m) (rel : Fin (2 ^ m) → ℝ) :
    (flatenZs m s rel).Pairwise
      (fun i j ↦ monomialFreedom (Finset.univ \ natToMonomial i) ≤
        monomialFreedom (Finset.univ \ natToMonomial j)) := by
  rw [flatenZs_def, genZAllLevels_eq, List.map_map]
  refine pairwise_flatten_map_range _ _ _ fun d i hi ↦ ?_
  simp only [Function.comp_apply, Finset.mem_sort, mem_subchannelLevel_genZStratum_iff hs] at hi
  exact hi.2

end FlatenZs

/-! ### 4. Algorithm 2 (`enhanced5G`), literal vs. prose, and swap theorems -/

section AlgorithmEnhanced5G

/-- Canonical reliability sequence $\mathcal{Q}_N$ sorting all $2^m$ sub-channels in ascending
reliability order. -/
def reliabilitySeq (m : ℕ) (rel : Fin (2 ^ m) → ℝ) : List (Fin (2 ^ m)) :=
  @Finset.sort (Fin (2 ^ m)) (Finset.univ : Finset (Fin (2 ^ m))) (ascRelLE rel)
    (Classical.decRel _) (instIsTransAscRelLE rel) (instAntisymmAscRelLE rel)
    (instTotalAscRelLE rel)

/-- Definitional formula for `reliabilitySeq`. -/
theorem reliabilitySeq_def (m : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    reliabilitySeq m rel =
      @Finset.sort (Fin (2 ^ m)) (Finset.univ : Finset (Fin (2 ^ m))) (ascRelLE rel)
        (Classical.decRel _) (instIsTransAscRelLE rel) (instAntisymmAscRelLE rel)
        (instTotalAscRelLE rel) := (rfl)

/-- `reliabilitySeq m rel` has exact length `2 ^ m`. -/
@[simp]
theorem length_reliabilitySeq (m : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    (reliabilitySeq m rel).length = 2 ^ m := by
  rw [reliabilitySeq_def, Finset.length_sort, Finset.card_univ, Fintype.card_fin]

/-- `reliabilitySeq m rel` has no duplicate indices. -/
theorem nodup_reliabilitySeq (m : ℕ) (rel : Fin (2 ^ m) → ℝ) :
    (reliabilitySeq m rel).Nodup :=
  @Finset.sort_nodup _ (Finset.univ : Finset (Fin (2 ^ m))) (ascRelLE rel) (Classical.decRel _)
    (instIsTransAscRelLE rel) (instAntisymmAscRelLE rel) (instTotalAscRelLE rel)

/-- Information sub-channel slice $\mathcal{Q}_K = \mathcal{Q}_N[N - K : \text{end}]$. -/
def polarInfoSeq {m : ℕ} (Q : List (Fin (2 ^ m))) (K : ℕ) : List (Fin (2 ^ m)) :=
  Q.drop (Q.length - K)

/-- Definitional formula for `polarInfoSeq`. -/
theorem polarInfoSeq_def {m : ℕ} (Q : List (Fin (2 ^ m))) (K : ℕ) :
    polarInfoSeq Q K = Q.drop (Q.length - K) := (rfl)

/-- **Threshold-cut characterization of `polarInfoSeq`**: if `S` has cardinality `K` and every
element outside `S` has strictly smaller reliability than every element in `S`, then
`(polarInfoSeq (reliabilitySeq m rel) K).toFinset = S`. -/
theorem toFinset_polarInfoSeq_eq_of_cut {m K : ℕ} (rel : Fin (2 ^ m) → ℝ)
    {S : Finset (Fin (2 ^ m))} (hcard : S.card = K)
    (hcut : ∀ x ∉ S, ∀ y ∈ S, rel x < rel y) :
    (polarInfoSeq (reliabilitySeq m rel) K).toFinset = S := by
  let Q := reliabilitySeq m rel
  have hQ_len : Q.length = 2 ^ m := length_reliabilitySeq m rel
  have hQ_nd : Q.Nodup := nodup_reliabilitySeq m rel
  have hK_le : K ≤ 2 ^ m := by
    have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; omega
  have hdrop_len : (Q.drop (Q.length - K)).length = K := by rw [List.length_drop, hQ_len]; omega
  have hdrop_nd : (Q.drop (Q.length - K)).Nodup := hQ_nd.drop
  have hcard_eq : (Q.drop (Q.length - K)).toFinset.card = S.card := by
    rw [List.toFinset_card_of_nodup hdrop_nd, hdrop_len, hcard]
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) hcard_eq.ge
  by_contra hyS
  have hpair : Q.Pairwise (ascRelLE rel) := by
    rw [show Q = reliabilitySeq m rel from rfl, reliabilitySeq_def]
    exact @Finset.pairwise_sort _ (Finset.univ : Finset (Fin (2 ^ m))) (ascRelLE rel)
      (Classical.decRel _) (instIsTransAscRelLE rel) (instAntisymmAscRelLE rel)
      (instTotalAscRelLE rel)
  have hy_drop : y ∈ Q.drop (Q.length - K) := List.mem_toFinset.mp hy
  rw [List.mem_iff_getElem] at hy_drop; obtain ⟨j, hj, hj_eq⟩ := hy_drop
  have hj_lt_K : j < K := by rwa [← hdrop_len]
  have htake_sub : (Q.take (Q.length - K)).toFinset ⊆ Sᶜ := by
    intro z hz; rw [Finset.mem_compl]; intro hzS
    have hz_take : z ∈ Q.take (Q.length - K) := List.mem_toFinset.mp hz
    rw [List.mem_iff_getElem] at hz_take; obtain ⟨i, hi, hi_eq⟩ := hz_take
    rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] at hi
    have hij : i < Q.length - K + j := by omega
    have hi_len : i < Q.length := by omega
    have hj_len : Q.length - K + j < Q.length := by rw [hQ_len] at *; omega
    have hrel := (List.pairwise_iff_getElem.mp hpair) i (Q.length - K + j) hi_len hj_len hij
    rw [List.getElem_take] at hi_eq; rw [List.getElem_drop] at hj_eq
    rw [hi_eq, hj_eq] at hrel
    have hlt := hcut y hyS z hzS
    rcases hrel with h | ⟨h, _⟩
    · exact absurd (lt_trans hlt h) (lt_irrefl _)
    · rw [h] at hlt; exact lt_irrefl _ hlt
  have htake_card : (Q.take (Q.length - K)).toFinset.card = 2 ^ m - K := by
    rw [List.toFinset_card_of_nodup hQ_nd.take, List.length_take, hQ_len]; omega
  have hcompl_card : (Sᶜ : Finset (Fin (2 ^ m))).card = 2 ^ m - K := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have htake_eq : (Q.take (Q.length - K)).toFinset = Sᶜ :=
    Finset.eq_of_subset_of_card_le htake_sub (by rw [htake_card, hcompl_card])
  have hy_take : y ∈ Q.take (Q.length - K) := by
    rw [← List.mem_toFinset, htake_eq, Finset.mem_compl]; exact hyS
  rw [List.mem_iff_getElem] at hy_take; obtain ⟨i, hi, hi_eq⟩ := hy_take
  rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] at hi
  rw [List.getElem_take] at hi_eq; rw [List.getElem_drop] at hj_eq
  have hi_len : i < Q.length := by omega
  have hj_len : Q.length - K + j < Q.length := by rw [hQ_len] at *; omega
  have heq_idx : i = Q.length - K + j :=
    (List.nodup_iff_injective_getElem.mp hQ_nd) (a₁ := ⟨i, hi_len⟩)
      (a₂ := ⟨Q.length - K + j, hj_len⟩) (hi_eq.trans hj_eq.symm) |> congrArg Fin.val
  omega

/-- Mapping a finset of sub-channel indices to its monomial set via `(subchannelIndexEquiv m).symm`.
-/
def subchannelSetToMonomials {m : ℕ} (S : Finset (Fin (2 ^ m))) : Finset (Finset (Fin m)) :=
  S.image fun i ↦ Finset.univ \ natToMonomial i

/-- Definitional formula for `subchannelSetToMonomials`. -/
theorem subchannelSetToMonomials_def {m : ℕ} (S : Finset (Fin (2 ^ m))) :
    subchannelSetToMonomials S = S.image fun i ↦ Finset.univ \ natToMonomial i := (rfl)

/-- Cardinality is preserved under `subchannelSetToMonomials`. -/
@[simp]
theorem card_subchannelSetToMonomials {m : ℕ} (S : Finset (Fin (2 ^ m))) :
    (subchannelSetToMonomials S).card = S.card :=
  Finset.card_image_of_injective S (subchannelIndexEquiv m).symm.injective

/-- Literal Algorithm 2: swaps prefix `Q_wmin.take π` out for
`Qbar_2wmin.take π`. -/
def enhanced5GLiteral {m : ℕ} (Q : List (Fin (2 ^ m))) (K r piMax : ℕ)
    (rel : Fin (2 ^ m) → ℝ) : Finset (Fin (2 ^ m)) :=
  let qK := polarInfoSeq Q K
  let qWmin := (flatenZs m r rel).filter (· ∈ qK)
  let qBar2Wmin := (flatenZs m (r - 1) rel).filter (· ∉ qK)
  let pi := min (min qWmin.length qBar2Wmin.length) piMax
  (qK.toFinset \ (qWmin.take pi).toFinset) ∪ (qBar2Wmin.take pi).toFinset

/-- Flattening of degree-`s` levels sorted in ascending reliability within each level. -/
def flatenZsAscRel (m s : ℕ) (rel : Fin (2 ^ m) → ℝ) : List (Fin (2 ^ m)) :=
  ((genZAllLevels m s).map fun L ↦
    @Finset.sort (Fin (2 ^ m)) (subchannelLevel L) (ascRelLE rel) (Classical.decRel _)
      (instIsTransAscRelLE rel) (instAntisymmAscRelLE rel) (instTotalAscRelLE rel)).flatten

/-- Prose-repaired Algorithm 2 (Section 5, line 1206): removes `π` elements of degree `r`
with maximum $|\lambda_f|$ and minimum reliability, and adds `π` excluded elements of degree
`r - 1` with minimum $|\lambda_f|$ and minimum reliability. -/
def enhanced5GProse {m : ℕ} (Q : List (Fin (2 ^ m))) (K r piMax : ℕ)
    (rel : Fin (2 ^ m) → ℝ) : Finset (Fin (2 ^ m)) :=
  let qK := polarInfoSeq Q K
  let qWmin := (flatenZs m r rel).filter (· ∈ qK)
  let qBar2Wmin := (flatenZsAscRel m (r - 1) rel).filter (· ∉ qK)
  let pi := min (min qWmin.length qBar2Wmin.length) piMax
  (qK.toFinset \ (qWmin.reverse.take pi).toFinset) ∪ (qBar2Wmin.take pi).toFinset

/-- Monomial-set image of `enhanced5GLiteral`. -/
def enhanced5GLiteralMonomials {m : ℕ} (Q : List (Fin (2 ^ m))) (K r piMax : ℕ)
    (rel : Fin (2 ^ m) → ℝ) : Finset (Finset (Fin m)) :=
  subchannelSetToMonomials (enhanced5GLiteral Q K r piMax rel)

/-- Monomial-set image of `enhanced5GProse`. -/
def enhanced5GProseMonomials {m : ℕ} (Q : List (Fin (2 ^ m))) (K r piMax : ℕ)
    (rel : Fin (2 ^ m) → ℝ) : Finset (Finset (Fin m)) :=
  subchannelSetToMonomials (enhanced5GProse Q K r piMax rel)

/-- **Cardinality preservation for general degree-`r`/`(r - 1)` swaps**: replacing `R ⊆ IBase`
with a disjoint subset `A` of equal size preserves `#((IBase \ R) ∪ A) = #IBase`. -/
theorem card_swap_degree {m : ℕ} {IBase R A : Finset (Finset (Fin m))}
    (hRI : R ⊆ IBase) (hAI : Disjoint A IBase) (hRA : R.card = A.card) :
    ((IBase \ R) ∪ A).card = IBase.card := by
  have hdisj : Disjoint (IBase \ R) A := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    Finset.disjoint_left.mp hAI hx2 (Finset.mem_sdiff.mp hx1).1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hRI]
  have hle : R.card ≤ IBase.card := Finset.card_le_card hRI; omega

/-- **Exact $|W_{w_{\min}}|$ reduction theorem (`I_r' ≠ ∅`)**: replacing `R ⊆ IBase ∩ Z_r` with
`A ⊆ Z_{r - 1} \ IBase` while staying decreasing with nonempty degree-`r` part preserves `w_min`
and reduces $|W_{w_{\min}}|$ by `∑ f ∈ R, 2 ^ (r + monomialFreedom f)` (`≥ 2 ^ r * R.card`). -/
theorem weightDistribution_swap_degree_nonempty {m r : ℕ} (hr : 1 ≤ r)
    {IBase R A : Finset (Finset (Fin m))} (hdecBase : IsDecreasingMonomialSet IBase)
    (hdec' : IsDecreasingMonomialSet ((IBase \ R) ∪ A))
    (hsupBase : IBase.sup Finset.card = r) (hRsub : R ⊆ IBase.filter (·.card = r))
    (hAdeg : ∀ f ∈ A, f.card = r - 1)
    (hneTop : (((IBase \ R) ∪ A).filter (·.card = r)).Nonempty) :
    Set.hammingMinDist
        (monomialCode ((IBase \ R) ∪ A) : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - r) ∧
      (monomialCode ((IBase \ R) ∪ A) :
          Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) +
        ∑ f ∈ R, 2 ^ (r + monomialFreedom f) =
      (monomialCode IBase : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) ∧
      2 ^ r * R.card ≤ ∑ f ∈ R, 2 ^ (r + monomialFreedom f) := by
  let I' := (IBase \ R) ∪ A
  have hsup' : I'.sup Finset.card = r := by
    refine le_antisymm (Finset.sup_le fun f hf ↦ ?_) ?_
    · rw [Finset.mem_union, Finset.mem_sdiff] at hf
      rcases hf with ⟨hfI, _⟩ | hfA
      · exact hsupBase ▸ Finset.le_sup hfI
      · have := hAdeg f hfA; omega
    · obtain ⟨f, hf⟩ := hneTop
      exact (Finset.mem_filter.mp hf).2 ▸ Finset.le_sup (Finset.mem_filter.mp hf).1
  have hfilt' : I'.filter (·.card = r) = IBase.filter (·.card = r) \ R := by
    ext f; simp only [I', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, fun ⟨⟨hfI, hfc⟩, hfR⟩ ↦ ⟨Or.inl ⟨hfI, hfR⟩, hfc⟩⟩
    rintro ⟨hfI | hfA, hfc⟩
    · exact ⟨⟨hfI.1, hfc⟩, hfI.2⟩
    · have := hAdeg f hfA; omega
  have hmin : Set.hammingMinDist (monomialCode I' : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (m - r) := by
    rw [hammingMinDist_monomialCode ⟨hneTop.choose, (Finset.mem_filter.mp hneTop.choose_spec).1⟩
      hdec', hsup']
  have hwdBase := weightDistribution_hammingMinDist_monomialCode hdecBase
  have hwd' := weightDistribution_hammingMinDist_monomialCode hdec'
  rw [hsupBase] at hwdBase; rw [hsup', hfilt'] at hwd'
  have hsum_split := Finset.sum_sdiff hRsub (f := fun f ↦ 2 ^ (r + monomialFreedom f))
  have hbound : 2 ^ r * R.card ≤ ∑ f ∈ R, 2 ^ (r + monomialFreedom f) := by
    calc 2 ^ r * R.card = ∑ _f ∈ R, 2 ^ r := by simp [mul_comm]
      _ ≤ ∑ f ∈ R, 2 ^ (r + monomialFreedom f) :=
        Finset.sum_le_sum fun f _ ↦ Nat.pow_le_pow_right (by decide) (Nat.le_add_right r _)
  refine ⟨hmin, ?_, hbound⟩; rw [hwd', hwdBase, hsum_split]

/-- **Extreme $w_{\min}$-doubling theorem (`I_r' = ∅`)**: removing all degree-`r` monomials
(`1 ≤ r ≤ m`) while adding degree-`(r - 1)` monomials doubles `w_min`. -/
theorem hammingMinDist_swap_degree_empty {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {IBase A : Finset (Finset (Fin m))} (hBaseNe : IBase.Nonempty)
    (hdecBase : IsDecreasingMonomialSet IBase) (hsupBase : IBase.sup Finset.card = r)
    (hAdeg : ∀ f ∈ A, f.card = r - 1)
    (hdec' : IsDecreasingMonomialSet ((IBase \ IBase.filter (·.card = r)) ∪ A))
    (hneTop' : (((IBase \ IBase.filter (·.card = r)) ∪ A).filter (·.card = r - 1)).Nonempty) :
    Set.hammingMinDist
        (monomialCode ((IBase \ IBase.filter (·.card = r)) ∪ A) :
          Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 * Set.hammingMinDist (monomialCode IBase : Set ((Fin m → ZMod 2) → ZMod 2)) := by
  let R := IBase.filter (·.card = r); let I' := (IBase \ R) ∪ A
  have hsup' : I'.sup Finset.card = r - 1 := by
    refine le_antisymm (Finset.sup_le fun f hf ↦ ?_) ?_
    · rw [Finset.mem_union, Finset.mem_sdiff] at hf
      rcases hf with ⟨hfI, hfR⟩ | hfA
      · have hle : f.card ≤ r := hsupBase ▸ Finset.le_sup hfI
        have hne : f.card ≠ r := fun heq ↦ hfR (Finset.mem_filter.mpr ⟨hfI, heq⟩)
        omega
      · exact (hAdeg f hfA).le
    · obtain ⟨f, hf⟩ := hneTop'
      exact (Finset.mem_filter.mp hf).2 ▸ Finset.le_sup (Finset.mem_filter.mp hf).1
  have hne' : I'.Nonempty := ⟨hneTop'.choose, (Finset.mem_filter.mp hneTop'.choose_spec).1⟩
  rw [hammingMinDist_monomialCode hne' hdec', hammingMinDist_monomialCode hBaseNe hdecBase,
    hsup', hsupBase]
  have hexp : m - (r - 1) = (m - r) + 1 := by omega
  rw [hexp, pow_succ']

end AlgorithmEnhanced5G

/-! ### 5. Concrete witnesses and Algorithm 2 literal vs. prose discrepancy -/

section ConcreteWitnesses

private lemma pairwise_ascRelLE_of_chain {m : ℕ} {rel : Fin (2 ^ m) → ℝ}
    {f g : Fin (2 ^ m) → ℕ} (hlift : ∀ {i j}, g i < f j → rel i < rel j)
    {L : List (Fin (2 ^ m))} (hchain : L.IsChain (fun i j ↦ g i < f j)) :
    L.Pairwise (ascRelLE rel) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons]; cases rest with
    | nil => simp
    | cons b t =>
      rw [List.isChain_cons_cons] at hchain; have hrest := ih hchain.2
      refine ⟨fun z hz ↦ Or.inl ?_, hrest⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact hlift hchain.1
      · have hab : rel a < rel b := hlift hchain.1
        rcases (List.pairwise_cons.mp hrest).1 z hzt with h1 | ⟨h1, _⟩
        · exact lt_trans hab h1
        · exact h1 ▸ hab

private lemma pairwise_descRelLE_of_chain {m : ℕ} {rel : Fin (2 ^ m) → ℝ}
    {f g : Fin (2 ^ m) → ℕ} (hlift : ∀ {i j}, g j < f i → rel j < rel i)
    {L : List (Fin (2 ^ m))} (hchain : L.IsChain (fun i j ↦ g j < f i)) :
    L.Pairwise (descRelLE rel) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons]; cases rest with
    | nil => simp
    | cons b t =>
      rw [List.isChain_cons_cons] at hchain; have hrest := ih hchain.2
      refine ⟨fun z hz ↦ Or.inl ?_, hrest⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact hlift hchain.1
      · have hba : rel b < rel a := hlift hchain.1
        rcases (List.pairwise_cons.mp hrest).1 z hzt with h1 | ⟨h1, _⟩
        · exact lt_trans h1 hba
        · exact h1 ▸ hba

/-! #### Concrete `m = 4, K = 7` witnesses -/

/-- Under canonical $\mathrm{PW}$, the $m = 4, K = 7, r = 2$ RM-polar prefix set equals
`InformationTheory.exampleDecreasingSetFour` (dim `7`, $w_{\min} = 4$, $|W_4| = 12$). -/
theorem rmPolarSet_four_seven_pw_eq :
    rmPolarSet 4 2 7 (polarizationWeight 4 pwBeta) = exampleDecreasingSetFour ∧
      Module.finrank (ZMod 2)
        (monomialCode (rmPolarSet 4 2 7 (polarizationWeight 4 pwBeta))) = 7 ∧
      Set.hammingMinDist
        (monomialCode (rmPolarSet 4 2 7 (polarizationWeight 4 pwBeta)) :
          Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4 ∧
      (monomialCode (rmPolarSet 4 2 7 (polarizationWeight 4 pwBeta)) :
        Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 4 = 12 := by
  have hcore_eq : rmCoreSet 4 2 = ({∅, {0}, {1}, {2}, {3}} : Finset (Finset (Fin 4))) := by
    ext f; simp only [mem_rmCoreSet_iff]; revert f; decide
  have hcore : (rmCoreSet 4 2).card = 5 := by rw [hcore_eq]; decide
  have hc0 : contribLevel 4 2 0 = ({({0, 1} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
    decide
  have hc1 : contribLevel 4 2 1 = ({({0, 2} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
    decide
  have hl0 : rmPolarLevel 4 2 0 (polarizationWeight 4 pwBeta) = [{0, 1}] := by
    rw [rmPolarLevel_def, hc0, Finset.sort_singleton]
  have hl1 : rmPolarLevel 4 2 1 (polarizationWeight 4 pwBeta) = [{0, 2}] := by
    rw [rmPolarLevel_def, hc1, Finset.sort_singleton]
  have hord : (rmPolarOrderedDegree 4 2 (polarizationWeight 4 pwBeta)).take 2 =
      [{0, 1}, {0, 2}] := by
    rw [rmPolarOrderedDegree_def]; simp [List.range_succ, hl0, hl1]
  have hset : rmPolarSet 4 2 7 (polarizationWeight 4 pwBeta) = exampleDecreasingSetFour := by
    rw [rmPolarSet_def, rmPolarPrefix_def, hcore, show 7 - 5 = 2 by decide, hord, hcore_eq]
    decide
  exact ⟨hset, hset ▸ finrank_monomialCode_exampleDecreasingSetFour,
    hset ▸ hammingMinDist_monomialCode_exampleDecreasingSetFour,
    hset ▸ weightDistribution_four_monomialCode_exampleDecreasingSetFour⟩

private def rel4SwapOrder : List (Fin (2 ^ 4)) :=
  [0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 12, 11, 13, 14, 15]

private def rel4SwapNat (i : Fin (2 ^ 4)) : ℕ :=
  rel4SwapOrder.findIdx (· == i)

private def rel4Swap (i : Fin (2 ^ 4)) : ℝ :=
  (rel4SwapNat i : ℝ)

/-- Concrete $m = 4, K = 7$ code-design witness: there exists a `monomialRelLE`-monotone
reliability order on `Fin (2 ^ 4)` for which `Q_7` (`|W_4| = 28`) is transformed by
`enhanced5GProse` (`r = 2`, `π_max = 1`) into `exampleDecreasingSetFour` (`|W_4| = 12`). -/
theorem example_four_seven_improvement :
    ∃ rel : Fin (2 ^ 4) → ℝ,
      (∀ g f : Finset (Fin 4), monomialRelLE g f →
        rel (subchannelIndex f) ≤ rel (subchannelIndex g)) ∧
      let Q := reliabilitySeq 4 rel
      let I0 := subchannelSetToMonomials (polarInfoSeq Q 7).toFinset
      let IProse := enhanced5GProseMonomials Q 7 2 1 rel
      IsDecreasingMonomialSet I0 ∧
        IProse = exampleDecreasingSetFour ∧
        Module.finrank (ZMod 2) (monomialCode I0) = 7 ∧
        Module.finrank (ZMod 2) (monomialCode IProse) = 7 ∧
        Set.hammingMinDist (monomialCode I0 : Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4 ∧
        Set.hammingMinDist (monomialCode IProse : Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4 ∧
        (monomialCode I0 : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 4 = 28 ∧
        (monomialCode IProse : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 4 = 12 := by
  refine ⟨rel4Swap, fun g f ⟨gStar, hsh, hsub⟩ ↦ ?_, ?_⟩
  · have hfin1 : ∀ a b : Finset (Fin 4), a.card = b.card →
        (∀ u : Fin 4, (b.filter (· ≤ u)).card ≤ (a.filter (· ≤ u)).card) →
        rel4SwapNat (subchannelIndex b) ≤ rel4SwapNat (subchannelIndex a) := by decide
    have hfin2 : ∀ a b : Finset (Fin 4), a ⊆ b →
        rel4SwapNat (subchannelIndex b) ≤ rel4SwapNat (subchannelIndex a) := by decide
    exact Nat.cast_le.mpr (le_trans (hfin2 gStar f hsub) (hfin1 g gStar hsh.1 hsh.2))
  · dsimp only
    let Q := reliabilitySeq 4 rel4Swap
    let I0 := subchannelSetToMonomials (polarInfoSeq Q 7).toFinset
    let IProse := enhanced5GProseMonomials Q 7 2 1 rel4Swap
    have hQ : Q = rel4SwapOrder := by
      have hnd : rel4SwapOrder.Nodup := by decide
      have hto : rel4SwapOrder.toFinset = Finset.univ := by decide
      rw [show Q = reliabilitySeq 4 rel4Swap from rfl, reliabilitySeq_def]
      convert (@List.toFinset_sort _ (ascRelLE rel4Swap) (Classical.decRel _)
        (instIsTransAscRelLE rel4Swap) (instAntisymmAscRelLE rel4Swap)
        (instTotalAscRelLE rel4Swap) inferInstance rel4SwapOrder hnd).mpr
        (pairwise_ascRelLE_of_chain (fun h ↦ Nat.cast_lt.mpr h)
          (by decide : rel4SwapOrder.IsChain (fun i j ↦ rel4SwapNat i < rel4SwapNat j)))
      exact hto.symm
    have hqK : polarInfoSeq Q 7 = [9, 10, 12, 11, 13, 14, 15] := by
      rw [polarInfoSeq_def, hQ]; decide
    have hI0_eq : I0 = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by
      change subchannelSetToMonomials (polarInfoSeq Q 7).toFinset = _; rw [hqK]; decide
    have hdec0 : IsDecreasingMonomialSet I0 := by
      rw [hI0_eq]; intro f g hf ⟨gStar, hsh, hgSub⟩
      have hsub : ∀ s t : Finset (Fin 4), s ∈ ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} :
          Finset (Finset (Fin 4))) → (∃ gStar, gStar.card = t.card ∧
            (∀ u : Fin 4, (gStar.filter (· ≤ u)).card ≤ (t.filter (· ≤ u)).card) ∧ gStar ⊆ s) →
          t ∈ ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))) := by
        decide
      exact hsub f g hf ⟨gStar, hsh.1.symm, hsh.2, hgSub⟩
    have hflat2 : flatenZs 4 2 rel4Swap = [12, 10, 9, 6, 5, 3] := by
      rw [flatenZs_def, genZAllLevels_eq, List.map_map]
      have hs0 : subchannelLevel (genZStratum 4 2 0) = ({12} : Finset (Fin (2 ^ 4))) := by decide
      have hs1 : subchannelLevel (genZStratum 4 2 1) = ({10} : Finset (Fin (2 ^ 4))) := by decide
      have hs2 : subchannelLevel (genZStratum 4 2 2) =
          ([9, 6] : List (Fin (2 ^ 4))).toFinset := by decide
      have hs3 : subchannelLevel (genZStratum 4 2 3) = ({5} : Finset (Fin (2 ^ 4))) := by decide
      have hs4 : subchannelLevel (genZStratum 4 2 4) = ({3} : Finset (Fin (2 ^ 4))) := by decide
      have hp2 : ([9, 6] : List (Fin (2 ^ 4))).Pairwise (descRelLE rel4Swap) :=
        pairwise_descRelLE_of_chain (fun h ↦ Nat.cast_lt.mpr h) (by decide)
      let dec : DecidableRel (descRelLE rel4Swap) := Classical.decRel _
      have hs2_sort : (@Finset.sort (Fin (2 ^ 4)) (subchannelLevel (genZStratum 4 2 2))
          (descRelLE rel4Swap) dec (instIsTransDescRelLE rel4Swap)
          (instAntisymmDescRelLE rel4Swap) (instTotalDescRelLE rel4Swap)) = [9, 6] := by
        rw [hs2]; exact (@List.toFinset_sort _ (descRelLE rel4Swap) dec
          (instIsTransDescRelLE rel4Swap) (instAntisymmDescRelLE rel4Swap)
          (instTotalDescRelLE rel4Swap) inferInstance [9, 6] (by decide)).mpr hp2
      have hsing : ∀ a : Fin (2 ^ 4),
          (@Finset.sort _ ({a} : Finset (Fin (2 ^ 4))) (descRelLE rel4Swap) dec
            (instIsTransDescRelLE rel4Swap) (instAntisymmDescRelLE rel4Swap)
            (instTotalDescRelLE rel4Swap)) = [a] := fun a ↦
        @Finset.sort_singleton _ (descRelLE rel4Swap) dec _ _ _ a
      have hL : (List.range (2 * (4 - 2) + 1)).map
          (fun d ↦ @Finset.sort (Fin (2 ^ 4)) (subchannelLevel (genZStratum 4 2 d))
            (descRelLE rel4Swap) (Classical.decRel _) (instIsTransDescRelLE rel4Swap)
            (instAntisymmDescRelLE rel4Swap) (instTotalDescRelLE rel4Swap)) =
          [[12], [10], [9, 6], [5], [3]] := by
        simp only [show 2 * (4 - 2) + 1 = 5 by decide, List.range_succ, List.range_zero,
          List.nil_append, List.map_append, List.map_cons, List.map_nil]
        change [@Finset.sort _ (subchannelLevel (genZStratum 4 2 0)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 2 1)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 2 2)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 2 3)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 2 4)) _ _ _ _ _] = _
        rw [hs2_sort, hs0, hs1, hs3, hs4, hsing, hsing, hsing, hsing]
      change ((List.range (2 * (4 - 2) + 1)).map
        (fun d ↦ @Finset.sort (Fin (2 ^ 4)) (subchannelLevel (genZStratum 4 2 d))
          (descRelLE rel4Swap) (Classical.decRel _) (instIsTransDescRelLE rel4Swap)
          (instAntisymmDescRelLE rel4Swap) (instTotalDescRelLE rel4Swap))).flatten = _
      rw [hL]; decide
    have hflat1 : flatenZsAscRel 4 1 rel4Swap = [14, 13, 11, 7] := by
      rw [flatenZsAscRel, genZAllLevels_eq, List.map_map]
      have hs0 : subchannelLevel (genZStratum 4 1 0) = ({14} : Finset (Fin (2 ^ 4))) := by decide
      have hs1 : subchannelLevel (genZStratum 4 1 1) = ({13} : Finset (Fin (2 ^ 4))) := by decide
      have hs2 : subchannelLevel (genZStratum 4 1 2) = ({11} : Finset (Fin (2 ^ 4))) := by decide
      have hs3 : subchannelLevel (genZStratum 4 1 3) = ({7} : Finset (Fin (2 ^ 4))) := by decide
      let dec : DecidableRel (ascRelLE rel4Swap) := Classical.decRel _
      have hsing : ∀ a : Fin (2 ^ 4),
          (@Finset.sort _ ({a} : Finset (Fin (2 ^ 4))) (ascRelLE rel4Swap) dec
            (instIsTransAscRelLE rel4Swap) (instAntisymmAscRelLE rel4Swap)
            (instTotalAscRelLE rel4Swap)) = [a] := fun a ↦
        @Finset.sort_singleton _ (ascRelLE rel4Swap) dec _ _ _ a
      have hL : (List.range (1 * (4 - 1) + 1)).map
          (fun d ↦ @Finset.sort (Fin (2 ^ 4)) (subchannelLevel (genZStratum 4 1 d))
            (ascRelLE rel4Swap) (Classical.decRel _) (instIsTransAscRelLE rel4Swap)
            (instAntisymmAscRelLE rel4Swap) (instTotalAscRelLE rel4Swap)) =
          [[14], [13], [11], [7]] := by
        simp only [show 1 * (4 - 1) + 1 = 4 by decide, List.range_succ, List.range_zero,
          List.nil_append, List.map_append, List.map_cons, List.map_nil]
        change [@Finset.sort _ (subchannelLevel (genZStratum 4 1 0)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 1 1)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 1 2)) _ _ _ _ _,
          @Finset.sort _ (subchannelLevel (genZStratum 4 1 3)) _ _ _ _ _] = _
        rw [hs0, hs1, hs2, hs3, hsing, hsing, hsing, hsing]
      change ((List.range (1 * (4 - 1) + 1)).map
        (fun d ↦ @Finset.sort (Fin (2 ^ 4)) (subchannelLevel (genZStratum 4 1 d))
          (ascRelLE rel4Swap) (Classical.decRel _) (instIsTransAscRelLE rel4Swap)
          (instAntisymmAscRelLE rel4Swap) (instTotalAscRelLE rel4Swap))).flatten = _
      rw [hL]; decide
    have hProse_idx : enhanced5GProse Q 7 2 1 rel4Swap =
        ([12, 10, 7, 11, 13, 14, 15] : List (Fin (2 ^ 4))).toFinset := by
      rw [enhanced5GProse, hqK, hflat2, hflat1]; decide
    have hProse_eq : IProse = exampleDecreasingSetFour := by
      change subchannelSetToMonomials (enhanced5GProse Q 7 2 1 rel4Swap) = _
      rw [hProse_idx]; decide
    have hI0_dim : Module.finrank (ZMod 2) (monomialCode I0) = 7 := by
      rw [finrank_monomialCode, hI0_eq]; decide
    have hI0_dmin :
        Set.hammingMinDist (monomialCode I0 : Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4 := by
      rw [hammingMinDist_monomialCode (hI0_eq ▸ ⟨∅, by decide⟩) hdec0, hI0_eq]
      have hsup : ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} :
          Finset (Finset (Fin 4))).sup Finset.card = 2 := by decide
      rw [hsup]; decide
    have hI0_wd :
        (monomialCode I0 : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 4 = 28 := by
      have h := weightDistribution_hammingMinDist_monomialCode hdec0; rw [hI0_eq] at h ⊢
      have hsup : ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} :
          Finset (Finset (Fin 4))).sup Finset.card = 2 := by decide
      rw [hsup, show 2 ^ (4 - 2) = 4 by decide] at h; rw [h]; decide
    refine ⟨hdec0, hProse_eq, hI0_dim, ?_, hI0_dmin, ?_, hI0_wd, ?_⟩
    · change Module.finrank (ZMod 2) (monomialCode IProse) = 7
      rw [hProse_eq]; exact finrank_monomialCode_exampleDecreasingSetFour
    · change Set.hammingMinDist (monomialCode IProse : Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4
      rw [hProse_eq]; exact hammingMinDist_monomialCode_exampleDecreasingSetFour
    · change (monomialCode IProse : Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 4 = 12
      rw [hProse_eq]; exact weightDistribution_four_monomialCode_exampleDecreasingSetFour

/-! #### Concrete `m = 6, K = 23` counterexample: literal vs. prose Algorithm 2 on `PW` -/

private def pwLowerNat6 (i : Fin (2 ^ 6)) : ℕ :=
  1000 * ((if i.1 % 2 = 1 then 1 else 0) + (if (i.1 / 16) % 2 = 1 then 2 else 0)) +
    1189 * ((if (i.1 / 2) % 2 = 1 then 1 else 0) + (if (i.1 / 32) % 2 = 1 then 2 else 0)) +
    1414 * (if (i.1 / 4) % 2 = 1 then 1 else 0) + 1681 * (if (i.1 / 8) % 2 = 1 then 1 else 0)

private def pwUpperNat6 (i : Fin (2 ^ 6)) : ℕ :=
  1000 * ((if i.1 % 2 = 1 then 1 else 0) + (if (i.1 / 16) % 2 = 1 then 2 else 0)) +
    1190 * ((if (i.1 / 2) % 2 = 1 then 1 else 0) + (if (i.1 / 32) % 2 = 1 then 2 else 0)) +
    1415 * (if (i.1 / 4) % 2 = 1 then 1 else 0) + 1682 * (if (i.1 / 8) % 2 = 1 then 1 else 0)

private lemma pwBeta_bounds_aux :
    (1189 : ℝ) / 1000 < pwBeta ∧ pwBeta < (1190 : ℝ) / 1000 ∧
    (1414 : ℝ) / 1000 < pwBeta ^ 2 ∧ pwBeta ^ 2 < (1415 : ℝ) / 1000 ∧
    (1681 : ℝ) / 1000 < pwBeta ^ 3 ∧ pwBeta ^ 3 < (1682 : ℝ) / 1000 := by
  refine ⟨lt_of_pow_lt_pow_left₀ 4 pwBeta_pos.le (by rw [pwBeta_pow_four]; norm_num),
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [pwBeta_pow_four]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [← pow_mul, pwBeta_pow_four]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [← pow_mul, pwBeta_pow_four]; norm_num),
    lt_of_pow_lt_pow_left₀ 4 (pow_nonneg pwBeta_pos.le 3)
      (by rw [← pow_mul, mul_comm 3 4, pow_mul, pwBeta_pow_four]; norm_num),
    lt_of_pow_lt_pow_left₀ 4 (by norm_num)
      (by rw [← pow_mul, mul_comm 3 4, pow_mul, pwBeta_pow_four]; norm_num)⟩

private lemma pw6_eq_poly (i : Fin (2 ^ 6)) :
    polarizationWeight 6 pwBeta i =
      ((if i.1 % 2 = 1 then 1 else 0) + (if (i.1 / 16) % 2 = 1 then 2 else 0)) +
      ((if (i.1 / 2) % 2 = 1 then 1 else 0) + (if (i.1 / 32) % 2 = 1 then 2 else 0)) * pwBeta +
      (if (i.1 / 4) % 2 = 1 then 1 else 0) * pwBeta ^ 2 +
      (if (i.1 / 8) % 2 = 1 then 1 else 0) * pwBeta ^ 3 := by
  rw [polarizationWeight_apply, Fin.sum_univ_six]
  have hb : ∀ j : ℕ, Nat.testBit i.1 j = decide ((i.1 / 2 ^ j) % 2 = 1) := fun j ↦ by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have h4 : pwBeta ^ 4 = 2 := pwBeta_pow_four
  have h5 : pwBeta ^ 5 = 2 * pwBeta := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pwBeta_pow_four, pow_one]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hb]
  norm_num [pow_zero, pow_one, h4, h5]; split_ifs <;> ring

private lemma pw6_between_bounds (i : Fin (2 ^ 6)) :
    (pwLowerNat6 i : ℝ) / 1000 ≤ polarizationWeight 6 pwBeta i ∧
      polarizationWeight 6 pwBeta i ≤ (pwUpperNat6 i : ℝ) / 1000 := by
  obtain ⟨h1l, h1u, h2l, h2u, h3l, h3u⟩ := pwBeta_bounds_aux
  rw [pw6_eq_poly, pwLowerNat6, pwUpperNat6]; push_cast; split_ifs <;> constructor <;> linarith

private lemma pw6_lt_of_upper_lt_lower {i j : Fin (2 ^ 6)} (h : pwUpperNat6 i < pwLowerNat6 j) :
    polarizationWeight 6 pwBeta i < polarizationWeight 6 pwBeta j := by
  have hi := (pw6_between_bounds i).2; have hj := (pw6_between_bounds j).1
  have hreal : (pwUpperNat6 i : ℝ) / 1000 < (pwLowerNat6 j : ℝ) / 1000 :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  linarith

private def qK23Cut : Finset (Fin (2 ^ 6)) :=
  Finset.univ.filter fun i : Fin (2 ^ 6) ↦ 5590 ≤ pwLowerNat6 i

private lemma polarInfoSeq_six_23_toFinset :
    (polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23).toFinset = qK23Cut := by
  refine toFinset_polarInfoSeq_eq_of_cut (polarizationWeight 6 pwBeta) (by decide)
    fun x hx y hy ↦ ?_
  apply pw6_lt_of_upper_lt_lower
  have hcut : ∀ a b : Fin (2 ^ 6), a ∉ qK23Cut → b ∈ qK23Cut → pwUpperNat6 a < pwLowerNat6 b := by
    decide
  exact hcut x y hx hy

private lemma flatenZs_filter_mem_six_23 :
    (flatenZs 6 3 (polarizationWeight 6 pwBeta)).filter
        (· ∈ polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23) =
      [56, 52] := by
  have hmem_iff : ∀ x, (x ∈ polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23) ↔
      x ∈ qK23Cut := fun x ↦ by rw [← List.mem_toFinset, polarInfoSeq_six_23_toFinset]
  have hpred : (flatenZs 6 3 (polarizationWeight 6 pwBeta)).filter
      (· ∈ polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23) =
      (flatenZs 6 3 (polarizationWeight 6 pwBeta)).filter (· ∈ qK23Cut) :=
    List.filter_congr fun x _ ↦ decide_eq_decide.mpr (hmem_iff x)
  rw [hpred, flatenZs_def, genZAllLevels_eq, List.map_map, List.filter_flatten, List.map_map]
  have h0 : subchannelLevel (genZStratum 6 3 0) = ({56} : Finset (Fin (2 ^ 6))) := by decide
  have h1 : subchannelLevel (genZStratum 6 3 1) = ({52} : Finset (Fin (2 ^ 6))) := by decide
  have hgt : ∀ d : ℕ, 2 ≤ d → d < 10 →
      ∀ x ∈ subchannelLevel (genZStratum 6 3 d), x ∉ qK23Cut := by decide
  have hfilt_gt : ∀ d : ℕ, 2 ≤ d → d < 10 →
      (@Finset.sort (Fin (2 ^ 6)) (subchannelLevel (genZStratum 6 3 d))
        (descRelLE (polarizationWeight 6 pwBeta)) (Classical.decRel _)
        (instIsTransDescRelLE _) (instAntisymmDescRelLE _) (instTotalDescRelLE _)).filter
        (· ∈ qK23Cut) = [] := by
    intro d hd1 hd2; rw [List.filter_eq_nil_iff]; intro x hx; rw [Finset.mem_sort] at hx
    simpa using hgt d hd1 hd2 x hx
  have hrange : List.range (3 * (6 - 3) + 1) = [0, 1] ++ [2, 3, 4, 5, 6, 7, 8, 9] := by decide
  have hzero_tail : ∀ L ∈ ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).map
      (fun d ↦ (@Finset.sort (Fin (2 ^ 6)) (subchannelLevel (genZStratum 6 3 d))
        (descRelLE (polarizationWeight 6 pwBeta)) (Classical.decRel _)
        (instIsTransDescRelLE _) (instAntisymmDescRelLE _) (instTotalDescRelLE _)).filter
        (· ∈ qK23Cut)), L = [] := by
    simp only [List.mem_map]; rintro l ⟨d, hd, rfl⟩
    have hd12 : 2 ≤ d ∧ d < 10 := by
      rcases (by simpa using hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact hfilt_gt d hd12.1 hd12.2
  have hflat_nil : (([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).map
      (fun d ↦ (@Finset.sort (Fin (2 ^ 6)) (subchannelLevel (genZStratum 6 3 d))
        (descRelLE (polarizationWeight 6 pwBeta)) (Classical.decRel _)
        (instIsTransDescRelLE _) (instAntisymmDescRelLE _) (instTotalDescRelLE _)).filter
        (· ∈ qK23Cut))).flatten = [] :=
    List.flatten_eq_nil_iff.mpr hzero_tail
  rw [hrange, List.map_append, List.flatten_append]
  simp only [Function.comp_def]
  rw [hflat_nil, List.append_nil]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  let dec : DecidableRel (descRelLE (polarizationWeight 6 pwBeta)) := Classical.decRel _
  have hsing : ∀ a : Fin (2 ^ 6),
      (@Finset.sort _ ({a} : Finset (Fin (2 ^ 6))) (descRelLE (polarizationWeight 6 pwBeta)) dec
        (instIsTransDescRelLE _) (instAntisymmDescRelLE _) (instTotalDescRelLE _)) = [a] :=
    fun a ↦ @Finset.sort_singleton _ (descRelLE (polarizationWeight 6 pwBeta)) dec _ _ _ a
  change ((@Finset.sort _ (subchannelLevel (genZStratum 6 3 0)) _ _ _ _ _).filter (· ∈ qK23Cut)) ++
    ((@Finset.sort _ (subchannelLevel (genZStratum 6 3 1)) _ _ _ _ _).filter (· ∈ qK23Cut)) = _
  rw [h0, h1, hsing, hsing]; decide

private lemma filter_not_mem_flatenZs_six_two_pw :
    ((flatenZs 6 2 (polarizationWeight 6 pwBeta)).filter
        (· ∉ polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23)) = [15] ∧
      ((flatenZsAscRel 6 2 (polarizationWeight 6 pwBeta)).filter
        (· ∉ polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23)) = [15] := by
  have hmem_iff : ∀ x, (x ∉ polarInfoSeq (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23) ↔
      x ∉ qK23Cut := fun x ↦ by rw [← List.mem_toFinset, polarInfoSeq_six_23_toFinset]
  have h15_in : ∀ l : List (Fin (2 ^ 6)), l.Nodup → l.toFinset = weightSlice 6 4 →
      l.filter (· ∉ qK23Cut) = [15] := fun l hnd hto ↦ by
    have hmem15 : (15 : Fin (2 ^ 6)) ∈ l := by rw [← List.mem_toFinset, hto]; decide
    have huniq : ∀ x ∈ l, x ∉ qK23Cut → x = 15 := fun x hx hnot ↦ by
      rw [← List.mem_toFinset, hto] at hx
      have hfin : ∀ y : Fin (2 ^ 6), y ∈ weightSlice 6 4 → y ∉ qK23Cut → y = 15 := by decide
      exact hfin x hx hnot
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem15
    rw [hl, List.filter_append, List.filter_cons]
    have h15_not : (15 : Fin (2 ^ 6)) ∉ qK23Cut := by decide
    have hnd' := hnd; rw [hl, List.nodup_append] at hnd'
    have hnot1 : l₁.filter (· ∉ qK23Cut) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx hnot
      have heq := huniq x (hl ▸ List.mem_append_left _ hx) (by simpa using hnot)
      exact hnd'.2.2 x hx 15 List.mem_cons_self heq
    have hnot2 : l₂.filter (· ∉ qK23Cut) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx hnot
      have heq := huniq x (hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        (by simpa using hnot)
      exact (List.nodup_cons.mp hnd'.2.1).1 (heq ▸ hx)
    rw [hnot1, hnot2, decide_eq_true h15_not, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      List.nil_append]
  have hnd_desc : (flatenZs 6 2 (polarizationWeight 6 pwBeta)).Nodup := nodup_flatenZs (by decide) _
  have hto_desc : (flatenZs 6 2 (polarizationWeight 6 pwBeta)).toFinset = weightSlice 6 4 := by
    simpa using toFinset_flatenZs (by decide : 2 ≤ 6) (polarizationWeight 6 pwBeta)
  have hnd_asc : (flatenZsAscRel 6 2 (polarizationWeight 6 pwBeta)).Nodup := by
    rw [flatenZsAscRel, genZAllLevels_eq, List.map_map]
    refine nodup_flatten_of_pairwise_disjoint ?_ ?_
    · simp only [List.mem_map, forall_exists_index, and_imp]; rintro l d _ rfl
      exact @Finset.sort_nodup _ (subchannelLevel (genZStratum 6 2 d)) (ascRelLE _)
        (Classical.decRel _) (instIsTransAscRelLE _) (instAntisymmAscRelLE _)
        (instTotalAscRelLE _)
    · rw [List.pairwise_map]
      refine (pairwise_lt_list_range _).imp fun {d₁ d₂} hlt i hi₁ hi₂ ↦ ?_
      rw [Function.comp_apply, Finset.mem_sort, mem_subchannelLevel_genZStratum_iff (by decide)]
        at hi₁ hi₂; omega
  have hto_asc : (flatenZsAscRel 6 2 (polarizationWeight 6 pwBeta)).toFinset = weightSlice 6 4 := by
    ext i; rw [List.mem_toFinset, flatenZsAscRel, genZAllLevels_eq, List.map_map, List.mem_flatten]
    simp only [List.mem_map, List.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨l, ⟨d, _, rfl⟩, hi⟩
      rw [Finset.mem_sort, mem_subchannelLevel_genZStratum_iff (by decide)] at hi
      exact mem_weightSlice_iff.mpr hi.1
    · intro hi; rw [mem_weightSlice_iff] at hi
      have hcard_c : (Finset.univ \ natToMonomial i).card = 2 := by
        have hle : (natToMonomial i).card ≤ 6 := by
          simpa using Finset.card_le_univ (natToMonomial i)
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hi]
      refine ⟨_, ⟨monomialFreedom (Finset.univ \ natToMonomial i),
        hcard_c ▸ Nat.lt_succ_of_le (monomialFreedom_le _), rfl⟩, ?_⟩
      rw [Finset.mem_sort, mem_subchannelLevel_genZStratum_iff (by decide)]; exact ⟨hi, rfl⟩
  rw [List.filter_congr (fun x _ ↦ decide_eq_decide.mpr (hmem_iff x)),
    List.filter_congr (fun x _ ↦ decide_eq_decide.mpr (hmem_iff x))]
  exact ⟨h15_in _ hnd_desc hto_desc, h15_in _ hnd_asc hto_asc⟩

/-- **Algorithm 2 literal vs. prose discrepancy on canonical $\mathrm{PW}$ ($m = 6, K = 23$)**:
for `Q = reliabilitySeq 6 (polarizationWeight 6 pwBeta)`, `K = 23`, `r = 3`, `π_max = 1`:
`enhanced5GLiteral` removes `{0, 1, 2}` (`56`, highest `PW`), breaking `IsDecreasingMonomialSet`,
lowering total `PW`, and yielding Eq. (1) sum `16 > 8 = |W_8(C(IProse))|`. -/
theorem alg2_literal_vs_prose_discrepancy_six_23 :
    let rel := polarizationWeight 6 pwBeta
    let Q := reliabilitySeq 6 rel
    let idxLit := enhanced5GLiteral Q 23 3 1 rel
    let idxProse := enhanced5GProse Q 23 3 1 rel
    let mLit := enhanced5GLiteralMonomials Q 23 3 1 rel
    let mProse := enhanced5GProseMonomials Q 23 3 1 rel
    (56 : Fin (2 ^ 6)) ∉ idxLit ∧ (52 : Fin (2 ^ 6)) ∈ idxLit ∧
      (52 : Fin (2 ^ 6)) ∉ idxProse ∧ (56 : Fin (2 ^ 6)) ∈ idxProse ∧
      ¬ IsDecreasingMonomialSet mLit ∧
      IsDecreasingMonomialSet mProse ∧
      (∑ i ∈ idxLit, rel i < ∑ i ∈ idxProse, rel i) ∧
      (∑ f ∈ mLit.filter (·.card = 3), 2 ^ (3 + monomialFreedom f) = 16 ∧
        (monomialCode mProse : Set ((Fin 6 → ZMod 2) → ZMod 2)).weightDistribution 8 = 8) := by
  dsimp only
  have hqK_set := polarInfoSeq_six_23_toFinset; have hqWmin := flatenZs_filter_mem_six_23
  obtain ⟨hBarLit, hBarProse⟩ := filter_not_mem_flatenZs_six_two_pw
  have hLit_eq : enhanced5GLiteral (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
      (polarizationWeight 6 pwBeta) = (qK23Cut \ {56}) ∪ {15} := by
    rw [enhanced5GLiteral, hqWmin, hBarLit, hqK_set]; decide
  have hProse_eq : enhanced5GProse (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
      (polarizationWeight 6 pwBeta) = (qK23Cut \ {52}) ∪ {15} := by
    rw [enhanced5GProse, hqWmin, hBarProse, hqK_set]; decide
  have hmLit_eq : enhanced5GLiteralMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
      23 3 1 (polarizationWeight 6 pwBeta) =
      subchannelSetToMonomials ((qK23Cut \ {56}) ∪ {15}) := by
    rw [enhanced5GLiteralMonomials, hLit_eq]
  have hmProse_eq : enhanced5GProseMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
      23 3 1 (polarizationWeight 6 pwBeta) =
      (Finset.univ.filter fun f : Finset (Fin 6) ↦ f.card ≤ 2) ∪ {{0, 1, 2}} := by
    rw [enhanced5GProseMonomials, hProse_eq]; decide
  have hnot_dec : ¬ IsDecreasingMonomialSet
      (enhanced5GLiteralMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
        23 3 1 (polarizationWeight 6 pwBeta)) := by
    intro hdec
    have h013 : ({0, 1, 3} : Finset (Fin 6)) ∈
        enhanced5GLiteralMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
          23 3 1 (polarizationWeight 6 pwBeta) := by rw [hmLit_eq]; decide
    have h012_not : ({0, 1, 2} : Finset (Fin 6)) ∉
        enhanced5GLiteralMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
          23 3 1 (polarizationWeight 6 pwBeta) := by rw [hmLit_eq]; decide
    exact h012_not (hdec h013 (monomialRelLE_of_monomialShiftLE
      ⟨by decide, fun t ↦ by fin_cases t <;> decide⟩))
  have hdec_prose : IsDecreasingMonomialSet
      (enhanced5GProseMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
        23 3 1 (polarizationWeight 6 pwBeta)) := by
    rw [hmProse_eq]
    have hcore : rmCoreSet 6 3 = Finset.univ.filter fun f : Finset (Fin 6) ↦ f.card ≤ 2 := by
      ext f; simp; omega
    have heq : (Finset.univ.filter fun f : Finset (Fin 6) ↦ f.card ≤ 2) ∪ {{0, 1, 2}} =
        rmCoreSet 6 3 ∪ ((Finset.range 0).biUnion (contribLevel 6 3) ∪ {{0, 1, 2}}) := by
      rw [hcore, Finset.range_zero, Finset.biUnion_empty, Finset.empty_union]
    rw [heq]; exact isDecreasingMonomialSet_of_rmCore_union_levelPrefix (by decide)
  have hpw_lt : ∑ i ∈ enhanced5GLiteral (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
        (polarizationWeight 6 pwBeta), polarizationWeight 6 pwBeta i <
      ∑ i ∈ enhanced5GProse (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
        (polarizationWeight 6 pwBeta), polarizationWeight 6 pwBeta i := by
    let common : Finset (Fin (2 ^ 6)) := ((qK23Cut \ {56}) \ {52}) ∪ {15}
    have hc1 : enhanced5GLiteral (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
        (polarizationWeight 6 pwBeta) = insert 52 common := by rw [hLit_eq]; decide
    have hc2 : enhanced5GProse (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
        (polarizationWeight 6 pwBeta) = insert 56 common := by rw [hProse_eq]; decide
    have h52c : (52 : Fin (2 ^ 6)) ∉ common := by decide
    have h56c : (56 : Fin (2 ^ 6)) ∉ common := by decide
    have h52_lt : polarizationWeight 6 pwBeta (52 : Fin (2 ^ 6)) <
        polarizationWeight 6 pwBeta (56 : Fin (2 ^ 6)) := pw6_lt_of_upper_lt_lower (by decide)
    rw [hc1, hc2, Finset.sum_insert h52c, Finset.sum_insert h56c]; linarith
  have heq2_lit : ∑ f ∈ (enhanced5GLiteralMonomials (reliabilitySeq 6 (polarizationWeight 6 pwBeta))
      23 3 1 (polarizationWeight 6 pwBeta)).filter (·.card = 3),
      2 ^ (3 + monomialFreedom f) = 16 := by rw [hmLit_eq]; decide
  have hwd_prose : (monomialCode (enhanced5GProseMonomials
      (reliabilitySeq 6 (polarizationWeight 6 pwBeta)) 23 3 1
      (polarizationWeight 6 pwBeta)) : Set ((Fin 6 → ZMod 2) → ZMod 2)).weightDistribution 8 =
      8 := by
    have h := weightDistribution_hammingMinDist_monomialCode hdec_prose; rw [hmProse_eq] at h ⊢
    have hsup : ((Finset.univ.filter fun f : Finset (Fin 6) ↦ f.card ≤ 2) ∪
        ({{0, 1, 2}} : Finset (Finset (Fin 6)))).sup Finset.card = 3 := by decide
    rw [hsup, show 2 ^ (6 - 3) = 8 by decide] at h; rw [h]; decide
  refine ⟨by rw [hLit_eq]; decide, by rw [hLit_eq]; decide,
    by rw [hProse_eq]; decide, by rw [hProse_eq]; decide,
    hnot_dec, hdec_prose, hpw_lt, heq2_lit, hwd_prose⟩

end ConcreteWitnesses

end Papers.arxiv_2506_15467
