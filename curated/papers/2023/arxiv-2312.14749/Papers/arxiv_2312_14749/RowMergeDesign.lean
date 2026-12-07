module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Zunker, Marvin Geiselhart, Lucas
   Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn, "Row-Merged Polar Codes:
   Analysis, Design and Decoder Implementation", arXiv:2312.14749 (v1),
   https://arxiv.org/abs/2312.14749v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2312_14749.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-Phase Greedy Row-Merge Selection and Candidate-Window Simplification

This module formalizes Section III-B (greedy two-phase row-merge selection, the candidate-window
simplification, and the outer acceptance criterion) of `arXiv:2312.14749v1`, together with its
Section IV-C zero-XOR precoding complexity consequences and concrete $N = 16$ witnesses, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14749.rowMergedMinDist`,
  `Papers.arxiv_2312_14749.rowMergedMinWeightCount`,
  `Papers.arxiv_2312_14749.minRowWeight_le_rowMergedMinDist`,
  `Papers.arxiv_2312_14749.ImprovesSpectrum`:
  minimum distance $d_{\min}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$, minimum-weight multiplicity
  $A_{d_{\min}}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$, the lower bound $w_{\min}(\mathcal{I}) \le
  d_{\min}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$, and strict lexicographic spectrum improvement.
* `Papers.arxiv_2312_14749.smallestIndices`,
  `Papers.arxiv_2312_14749.smallestIndicesFinset`,
  `Papers.arxiv_2312_14749.mergeCandidateFrozen`,
  `Papers.arxiv_2312_14749.bestMergeStep`:
  sorted smallest-$k$ candidate windowing and the inner greedy scan over pre-transformable cosets.
* `Papers.arxiv_2312_14749.mergeRowsWindowed`, `Papers.arxiv_2312_14749.mergeRows`,
  `Papers.arxiv_2312_14749.mergeRowsTwo`, `Papers.arxiv_2312_14749.literalMergeRows`,
  `Papers.arxiv_2312_14749.validRowMerges_mergeRowsWindowed`,
  `Papers.arxiv_2312_14749.disjointFrozenTargets_mergeRowsWindowed`,
  `Papers.arxiv_2312_14749.spectrum_mono_mergeRowsWindowed`,
  `Papers.arxiv_2312_14749.mergeRowsWindowed_locally_optimal`,
  `Papers.arxiv_2312_14749.mergeRows_locally_optimal`:
  well-founded two-phase greedy row-merge selection, its two-index window specialization,
  structural validity, spectrum monotonicity, zero XOR overhead, and single-pair local optimality
  at termination.

## Source correspondence

* `sec_design.tex`: lines 75–138 (Alg. `alg:row_merge`,
  Rem. `rk:simplification`)
* `sec_results.tex`: lines 153–167

## Formalization Notes

* `sec_design.tex:111`: the outer acceptance check of Alg. `alg:row_merge` writes
  $A_{d_{\min}}^* < A_{d_{\min}}^{**}$, omitting the strict distance-improvement case
  $d_{\min}^* > d_{\min}^{**}$ tested in the inner loop at lines 105–106. On $n = 4$,
  $\mathcal{I} = \{3, 15\}$, `literalMergeRows` rejects the distance-doubling merge $(3, 13)$
  (returning $\emptyset$ with $d_{\min} = 4$ and $A_4 = 1$ because $A_8 = 2 \not< 1$), whereas
  repaired `mergeRows` accepts $(3, 13)$ and achieves $d_{\min} = 8$
  (`erratum2_literalMergeRows_rejects_distance_increase`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix TauCeti InformationTheory
open scoped BigOperators

/-! ### Section III-B.1: Row-Merge Spectrum Metrics and Lexicographic Improvement -/

/-- Minimum Hamming distance $d_{\min}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$ of the row-merged
polar code with rate-profile $\mathcal{I}$ and row-merge pairs $\mathcal{R}$. -/
noncomputable def rowMergedMinDist (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) : ℕ :=
  Set.hammingMinDist (rowMergedPolarCode n I R : Set (Fin (2 ^ n) → ZMod 2))

theorem rowMergedMinDist_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    rowMergedMinDist n I R =
      Set.hammingMinDist (rowMergedPolarCode n I R : Set (Fin (2 ^ n) → ZMod 2)) := (rfl)

@[simp] theorem rowMergedMinDist_empty_right (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    rowMergedMinDist n I ∅ = minRowWeight n I := by
  rw [rowMergedMinDist_def, rowMergedPolarCode_empty_eq_polarCode, minRowWeight_def]

@[simp] theorem rowMergedMinDist_empty_left (n : ℕ)
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    rowMergedMinDist n ∅ R = 0 := by
  rw [rowMergedMinDist_def, rowMergedPolarCode_def, ptpcCode_empty]
  exact Set.hammingMinDist_eq_zero_of_subsingleton fun x hx y hy ↦ by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; rw [hx, hy]

/-- Number of minimum-weight codewords $A_{d_{\min}}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$ of the
row-merged polar code with rate-profile $\mathcal{I}$ and row-merge pairs $\mathcal{R}$. -/
noncomputable def rowMergedMinWeightCount (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) : ℕ :=
  (rowMergedPolarCode n I R : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution
    (rowMergedMinDist n I R)

theorem rowMergedMinWeightCount_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    rowMergedMinWeightCount n I R =
      (rowMergedPolarCode n I R : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution
        (rowMergedMinDist n I R) := (rfl)

@[simp] theorem rowMergedMinWeightCount_empty_right (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    rowMergedMinWeightCount n I ∅ =
      (polarCode n I : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution (minRowWeight n I) := by
  rw [rowMergedMinWeightCount_def, rowMergedPolarCode_empty_eq_polarCode,
    rowMergedMinDist_empty_right]

private theorem zmod_two_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

/-- For every valid set of row-merges $\mathcal{R}$, the minimum distance of the row-merged polar
code $\mathcal{P}(\mathcal{I}, \mathcal{R})$ is bounded below by the plain polar minimum row weight
$w_{\min}(\mathcal{I})$. -/
theorem minRowWeight_le_rowMergedMinDist {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} (hR : ValidRowMerges I R) :
    minRowWeight n I ≤ rowMergedMinDist n I R := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  · have hsys := isSystematicPreTransform_rowMergeMatrix hR
    rw [rowMergedMinDist_def, rowMergedPolarCode_def,
      hammingMinDist_ptpcCode_eq_inf'_messages hsys.isPreTransformMatrix hI]
    refine Finset.le_inf' _ _ fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hm0
    let S : Finset (Fin (2 ^ n)) := I.filter fun i ↦ rateProfileVec I m i ≠ 0
    have hS : S.Nonempty := ⟨r₀.1, Finset.mem_filter.mpr ⟨r₀.2, by simpa [r₀.2] using hr₀⟩⟩
    let i₀ := S.min' hS
    have hi₀S := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hmi₀ : m ⟨i₀, hi₀S.1⟩ = 1 :=
      (zmod_two_eq_zero_or_one' _).resolve_left (by simpa [hi₀S.1] using hi₀S.2)
    have hui₀ : ptpcPreTransform I (rowMergeMatrix I R) m i₀ = 1 := by
      rw [ptpcPreTransform_apply_of_isSystematicPreTransform hsys m hi₀S.1, hmi₀]
    have humin : ∀ k < i₀, ptpcPreTransform I (rowMergeMatrix I R) m k = 0 := by
      intro k hk
      by_cases hkI : k ∈ I
      · rw [ptpcPreTransform_apply_of_isSystematicPreTransform hsys m hkI]
        by_contra hmk
        exact not_le_of_gt hk
          (Finset.min'_le S k (Finset.mem_filter.mpr ⟨hkI, by simpa [hkI] using hmk⟩))
      · rw [ptpcPreTransform_eq_sum_lt_of_notMem hsys.isPreTransformMatrix.isUpperTriangular m hkI]
        refine Finset.sum_eq_zero fun h hh ↦ ?_
        have hlt : h < i₀ := (Finset.mem_filter.mp hh).2.trans hk
        have hvh : rateProfileVec I m h = 0 := by
          by_cases hhI : h ∈ I
          · by_contra hvh0
            exact not_le_of_gt hlt (Finset.min'_le S h (Finset.mem_filter.mpr ⟨hhI, hvh0⟩))
          · exact rateProfileVec_apply_notMem I m hhI
        rw [hvh, zero_mul]
    calc
      minRowWeight n I ≤ hammingNorm (polarTransformRow n i₀) := minRowWeight_le_hammingNorm hi₀S.1
      _ = 2 ^ i₀.1.popcount := hammingNorm_polarTransformRow n i₀
      _ ≤ hammingNorm (ptpcPreTransform I (rowMergeMatrix I R) m ᵥ* polarTransformMatrix n) :=
        hammingNorm_vecMul_polarTransformMatrix_ge_of_min hui₀ humin

/-- Strict lexicographic improvement relation on pairs $(d_{\min}, A_{d_{\min}})$: either the
minimum distance remains equal with strictly fewer minimum-weight codewords, or the minimum
distance strictly increases. -/
def ImprovesSpectrum (dOld aOld dNew aNew : ℕ) : Prop :=
  (dNew = dOld ∧ aNew < aOld) ∨ dOld < dNew

theorem improvesSpectrum_def (dOld aOld dNew aNew : ℕ) :
    ImprovesSpectrum dOld aOld dNew aNew = ((dNew = dOld ∧ aNew < aOld) ∨ dOld < dNew) := (rfl)

@[simp, grind =] theorem improvesSpectrum_iff {dOld aOld dNew aNew : ℕ} :
    ImprovesSpectrum dOld aOld dNew aNew ↔ (dNew = dOld ∧ aNew < aOld) ∨ dOld < dNew := Iff.rfl

/-- Decidability of `ImprovesSpectrum`. -/
instance instDecidableImprovesSpectrum (dOld aOld dNew aNew : ℕ) :
    Decidable (ImprovesSpectrum dOld aOld dNew aNew) :=
  inferInstanceAs (Decidable ((dNew = dOld ∧ aNew < aOld) ∨ dOld < dNew))

/-- Irreflexivity of `ImprovesSpectrum`. -/
theorem ImprovesSpectrum.irrefl (d a : ℕ) : ¬ ImprovesSpectrum d a d a := by
  simp [ImprovesSpectrum]

/-- Transitivity of `ImprovesSpectrum`. -/
theorem ImprovesSpectrum.trans {d₁ a₁ d₂ a₂ d₃ a₃ : ℕ}
    (h₁₂ : ImprovesSpectrum d₁ a₁ d₂ a₂) (h₂₃ : ImprovesSpectrum d₂ a₂ d₃ a₃) :
    ImprovesSpectrum d₁ a₁ d₃ a₃ := by
  rw [improvesSpectrum_iff] at h₁₂ h₂₃ ⊢; omega

/-- `ImprovesSpectrum` never decreases the minimum distance. -/
theorem ImprovesSpectrum.le_dist {dOld aOld dNew aNew : ℕ}
    (h : ImprovesSpectrum dOld aOld dNew aNew) : dOld ≤ dNew := by
  rw [improvesSpectrum_iff] at h; omega

/-- Under `ImprovesSpectrum`, if the minimum distance is unchanged then the minimum-weight
multiplicity strictly decreases. -/
theorem ImprovesSpectrum.lt_count_of_eq_dist {dOld aOld dNew aNew : ℕ}
    (h : ImprovesSpectrum dOld aOld dNew aNew) (hd : dNew = dOld) : aNew < aOld := by
  rw [improvesSpectrum_iff] at h; omega

/-! ### Section III-B.2: Candidate Windowing and Greedy Inner Scan -/

/-- Sorted list of the at most $k$ smallest elements of a finite set $S$ in a linear order. -/
def smallestIndices {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) : List α :=
  (S.sort (· ≤ ·)).take k

theorem smallestIndices_def {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) :
    smallestIndices k S = (S.sort (· ≤ ·)).take k := (rfl)

@[simp] theorem smallestIndices_zero {α : Type*} [LinearOrder α] (S : Finset α) :
    smallestIndices 0 S = [] := by simp [smallestIndices_def]

/-- `smallestIndices k S` contains no duplicate elements. -/
theorem nodup_smallestIndices {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) :
    (smallestIndices k S).Nodup :=
  (S.sort_nodup (· ≤ ·)).take

/-- When $\lvert S \rvert \le k$, `smallestIndices k S` equals the full sorted list of $S$. -/
theorem smallestIndices_of_card_le {α : Type*} [LinearOrder α] {k : ℕ} {S : Finset α}
    (hk : S.card ≤ k) : smallestIndices k S = S.sort (· ≤ ·) := by
  rw [smallestIndices_def, List.take_of_length_le]; rwa [Finset.length_sort]

/-- Finite-set wrapper for the at most $k$ smallest elements of $S$. -/
def smallestIndicesFinset {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) : Finset α :=
  (smallestIndices k S).toFinset

theorem smallestIndicesFinset_def {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) :
    smallestIndicesFinset k S = (smallestIndices k S).toFinset := (rfl)

@[simp] theorem mem_smallestIndicesFinset {α : Type*} [LinearOrder α] {k : ℕ} {S : Finset α}
    {x : α} : x ∈ smallestIndicesFinset k S ↔ x ∈ smallestIndices k S :=
  List.mem_toFinset

@[simp] theorem smallestIndicesFinset_zero {α : Type*} [LinearOrder α] (S : Finset α) :
    smallestIndicesFinset 0 S = ∅ := by simp [smallestIndicesFinset_def]

/-- `smallestIndicesFinset k S` is a subset of $S$. -/
theorem smallestIndicesFinset_subset {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) :
    smallestIndicesFinset k S ⊆ S := fun _ hx ↦
  (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (mem_smallestIndicesFinset.mp hx))

/-- Exact cardinality $\min(k, \lvert S \rvert)$ of `smallestIndicesFinset k S`. -/
theorem card_smallestIndicesFinset {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) :
    (smallestIndicesFinset k S).card = min k S.card := by
  rw [smallestIndicesFinset_def, List.toFinset_card_of_nodup (nodup_smallestIndices k S),
    smallestIndices_def, List.length_take, Finset.length_sort]

/-- `smallestIndicesFinset k S` has at most $k$ elements. -/
theorem card_smallestIndicesFinset_le {α : Type*} [LinearOrder α] (k : ℕ) (S : Finset α) :
    (smallestIndicesFinset k S).card ≤ k := by
  rw [card_smallestIndicesFinset]; exact Nat.min_le_left k S.card

/-- Every element of `smallestIndicesFinset k S` is strictly smaller than every excluded element of
$S \setminus \mathrm{smallestIndicesFinset}(k, S)$. -/
theorem lt_of_mem_smallestIndicesFinset_of_mem_sdiff {α : Type*} [LinearOrder α] {k : ℕ}
    {S : Finset α} {x y : α} (hx : x ∈ smallestIndicesFinset k S)
    (hy : y ∈ S \ smallestIndicesFinset k S) : x < y := by
  rw [mem_smallestIndicesFinset, smallestIndices_def] at hx
  rw [Finset.mem_sdiff, mem_smallestIndicesFinset, smallestIndices_def] at hy
  have hpair : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  rw [← List.take_append_drop k (S.sort (· ≤ ·))] at hpair
  have hy_sort : y ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hy.1
  rw [← List.take_append_drop k (S.sort (· ≤ ·)), List.mem_append] at hy_sort
  exact (List.pairwise_append.mp hpair).2.2 x hx y (hy_sort.resolve_left hy.2)

/-- When $\lvert S \rvert \le k$, `smallestIndicesFinset k S` recovers all of $S$. -/
theorem smallestIndicesFinset_of_card_le {α : Type*} [LinearOrder α] {k : ℕ} {S : Finset α}
    (hk : S.card ≤ k) : smallestIndicesFinset k S = S := by
  rw [smallestIndicesFinset_def, smallestIndices_of_card_le hk, Finset.sort_toFinset]

@[simp] theorem smallestIndicesFinset_card {α : Type*} [LinearOrder α] (S : Finset α) :
    smallestIndicesFinset S.card S = S :=
  smallestIndicesFinset_of_card_le le_rfl

/-- Windowed list of candidate dynamic-frozen targets $\mathcal{D}'$ for pre-transformable coset
index $i$: restricts to weight-increasing targets $\mathcal{F}_i^* \setminus \mathcal{D}$ when
`increaseWeight = true`, and to all subsequent unused frozen indices
$(\mathcal{F}_i^* \cup \mathcal{F}_i^\circ) \setminus \mathcal{D}$ when `increaseWeight = false`,
retaining the `window` smallest indices. -/
def mergeCandidateFrozen (increaseWeight : Bool) (window : ℕ) (n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) : List (Fin (2 ^ n)) :=
  if increaseWeight then
    smallestIndices window (weightIncreasingFrozen n I i \ D)
  else
    smallestIndices window
      ((weightIncreasingFrozen n I i ∪ weightNonIncreasingFrozen n I i) \ D)

theorem mergeCandidateFrozen_def (increaseWeight : Bool) (window : ℕ) (n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    mergeCandidateFrozen increaseWeight window n I D i =
      if increaseWeight then
        smallestIndices window (weightIncreasingFrozen n I i \ D)
      else
        smallestIndices window
          ((weightIncreasingFrozen n I i ∪ weightNonIncreasingFrozen n I i) \ D) := (rfl)

@[simp] theorem mergeCandidateFrozen_true (window : ℕ) (n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    mergeCandidateFrozen true window n I D i =
      smallestIndices window (weightIncreasingFrozen n I i \ D) := (rfl)

@[simp] theorem mergeCandidateFrozen_false (window : ℕ) (n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    mergeCandidateFrozen false window n I D i =
      smallestIndices window
        ((weightIncreasingFrozen n I i ∪ weightNonIncreasingFrozen n I i) \ D) := (rfl)

/-- Every candidate $f$ produced by `mergeCandidateFrozen` is an unused frozen index strictly after
$i$. -/
theorem mem_mergeCandidateFrozen_subsequent_frozen {increaseWeight : Bool} {window n : ℕ}
    {I D : Finset (Fin (2 ^ n))} {i f : Fin (2 ^ n)}
    (hf : f ∈ mergeCandidateFrozen increaseWeight window n I D i) :
    f ∉ I ∧ i < f ∧ f ∉ D := by
  cases increaseWeight
  · rw [mergeCandidateFrozen_false] at hf
    have hmem := smallestIndicesFinset_subset window _ (mem_smallestIndicesFinset.mpr hf)
    rw [weightIncreasingFrozen_union_weightNonIncreasingFrozen, Finset.mem_sdiff,
      Finset.mem_filter, mem_frozenSet] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  · rw [mergeCandidateFrozen_true] at hf
    have hmem := smallestIndicesFinset_subset window _ (mem_smallestIndicesFinset.mpr hf)
    rw [Finset.mem_sdiff, mem_weightIncreasingFrozen] at hmem
    exact ⟨hmem.1.1, hmem.1.2.1, hmem.2⟩

/-- When $2^n \le \mathrm{window}$ and `increaseWeight = false`, `mergeCandidateFrozen` exhausts
all unused subsequent frozen indices $\{f \in \mathcal{F} \mid i < f\} \setminus \mathcal{D}$. -/
theorem toFinset_mergeCandidateFrozen_false_of_two_pow_le {window n : ℕ} (hw : 2 ^ n ≤ window)
    (I D : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    (mergeCandidateFrozen false window n I D i).toFinset =
      (frozenSet I).filter (fun f ↦ i < f) \ D := by
  rw [mergeCandidateFrozen_false, ← smallestIndicesFinset_def,
    weightIncreasingFrozen_union_weightNonIncreasingFrozen]
  exact smallestIndicesFinset_of_card_le ((Finset.card_le_univ _).trans (by simp [hw]))

private noncomputable def evalCandidateStep (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (acc : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)))
    (p : Fin (2 ^ n) × Fin (2 ^ n)) : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)) :=
  let R' := insert p R
  let dCand := rowMergedMinDist n I R'
  let aCand := rowMergedMinWeightCount n I R'
  if ImprovesSpectrum acc.1 acc.2.1 dCand aCand then (dCand, aCand, some p) else acc

private def candidatePairsList (increaseWeight : Bool) (window n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (iList : List (Fin (2 ^ n))) :
    List (Fin (2 ^ n) × Fin (2 ^ n)) :=
  iList.flatMap fun i ↦
    (mergeCandidateFrozen increaseWeight window n I D i).map fun f ↦ (i, f)

/-- Single greedy inner scan over all sorted pre-transformable coset indices
$i \in \mathcal{I}_{w_{\min}}^*$ and candidate dynamic-frozen targets
$f \in \mathrm{mergeCandidateFrozen}$, returning the updated best pair $(d^*, A^*, \mathrm{opt})$
starting from $(d_{\mathrm{init}}, A_{\mathrm{init}}, \mathrm{none})$. -/
noncomputable def bestMergeStep (increaseWeight : Bool) (window n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dInit aInit : ℕ) : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)) :=
  (candidatePairsList increaseWeight window n I D
      ((preTransformableIndices n I).sort (· ≤ ·))).foldl
    (evalCandidateStep n I R) (dInit, aInit, none)

theorem bestMergeStep_def (increaseWeight : Bool) (window n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dInit aInit : ℕ) :
    bestMergeStep increaseWeight window n I D R dInit aInit =
      (((preTransformableIndices n I).sort (· ≤ ·)).flatMap fun i ↦
          (mergeCandidateFrozen increaseWeight window n I D i).map fun f ↦ (i, f)).foldl
        (fun acc p ↦
          let R' := insert p R
          let dCand := rowMergedMinDist n I R'
          let aCand := rowMergedMinWeightCount n I R'
          if ImprovesSpectrum acc.1 acc.2.1 dCand aCand then
            (dCand, aCand, some p)
          else
            acc)
        (dInit, aInit, none) := (rfl)

private theorem foldl_evalCandidateStep_invariant {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} {dInit aInit : ℕ}
    {P : Fin (2 ^ n) × Fin (2 ^ n) → Prop}
    (ps : List (Fin (2 ^ n) × Fin (2 ^ n))) (hps : ∀ p ∈ ps, P p)
    (acc : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)))
    (hacc :
      match acc.2.2 with
      | none => acc.1 = dInit ∧ acc.2.1 = aInit
      | some p =>
          P p ∧ ImprovesSpectrum dInit aInit acc.1 acc.2.1 ∧
            acc.1 = rowMergedMinDist n I (insert p R) ∧
            acc.2.1 = rowMergedMinWeightCount n I (insert p R)) :
    let res := ps.foldl (evalCandidateStep n I R) acc
    (match res.2.2 with
      | none =>
          res.1 = dInit ∧ res.2.1 = aInit ∧
            ∀ p ∈ ps,
              ¬ ImprovesSpectrum dInit aInit
                (rowMergedMinDist n I (insert p R))
                (rowMergedMinWeightCount n I (insert p R))
      | some p =>
          P p ∧ ImprovesSpectrum dInit aInit res.1 res.2.1 ∧
            res.1 = rowMergedMinDist n I (insert p R) ∧
            res.2.1 = rowMergedMinWeightCount n I (insert p R)) := by
  induction ps generalizing acc with
  | nil =>
    dsimp only [List.foldl_nil]
    cases hopt : acc.2.2 <;> rw [hopt] at hacc
    · exact ⟨hacc.1, hacc.2, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
    · exact hacc
  | cons q qs ih =>
    dsimp only [List.foldl_cons]
    have hqP : P q := hps q List.mem_cons_self
    have hqsP : ∀ p ∈ qs, P p := fun p hp ↦ hps p (List.mem_cons_of_mem q hp)
    let acc' := evalCandidateStep n I R acc q
    have hacc' :
        match acc'.2.2 with
        | none => acc'.1 = dInit ∧ acc'.2.1 = aInit
        | some p =>
            P p ∧ ImprovesSpectrum dInit aInit acc'.1 acc'.2.1 ∧
              acc'.1 = rowMergedMinDist n I (insert p R) ∧
              acc'.2.1 = rowMergedMinWeightCount n I (insert p R) := by
      dsimp only [acc', evalCandidateStep]
      split_ifs with himp
      · refine ⟨hqP, ?_, rfl, rfl⟩
        cases hopt : acc.2.2 <;> rw [hopt] at hacc
        · rwa [← hacc.1, ← hacc.2]
        · exact hacc.2.1.trans himp
      · exact hacc
    have hres := ih hqsP acc' hacc'
    dsimp only at hres ⊢
    cases hres_opt : (qs.foldl (evalCandidateStep n I R) acc').2.2 with
    | none =>
      rw [hres_opt] at hres
      refine ⟨hres.1, hres.2.1, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hpqs
      · have hacc'_none : acc'.2.2 = none := by
          cases hopt' : acc'.2.2 with
          | none => rfl
          | some p₁ =>
            exfalso
            have hsub : ∀ (xs : List (Fin (2 ^ n) × Fin (2 ^ n)))
                (a : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n))),
                (∃ p₂, a.2.2 = some p₂) →
                ∃ p₃, (xs.foldl (evalCandidateStep n I R) a).2.2 = some p₃ := by
              intro xs
              induction xs with
              | nil => intro a ha; exact ha
              | cons x xs ihx =>
                intro a ha; apply ihx; dsimp only [evalCandidateStep]
                split_ifs; exacts [⟨x, rfl⟩, ha]
            obtain ⟨p₃, hp₃⟩ := hsub qs acc' ⟨p₁, hopt'⟩
            rw [hres_opt] at hp₃; cases hp₃
        have hacc_none : acc.2.2 = none := by
          dsimp only [acc', evalCandidateStep] at hacc'_none
          split_ifs at hacc'_none; exact hacc'_none
        rw [hacc_none] at hacc
        dsimp only [acc', evalCandidateStep] at hacc'_none
        split_ifs at hacc'_none with himp
        rwa [hacc.1, hacc.2] at himp
      · exact hres.2.2 p hpqs
    | some p => rw [hres_opt] at hres; exact hres

private theorem mem_candidatePairsList_iff {increaseWeight : Bool} {window n : ℕ}
    {I D : Finset (Fin (2 ^ n))} {iList : List (Fin (2 ^ n))}
    {p : Fin (2 ^ n) × Fin (2 ^ n)} :
    p ∈ candidatePairsList increaseWeight window n I D iList ↔
      p.1 ∈ iList ∧ p.2 ∈ mergeCandidateFrozen increaseWeight window n I D p.1 := by
  rcases p with ⟨i, f⟩
  simp only [candidatePairsList, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, hi', _, hf', rfl, rfl⟩ ↦ ⟨hi', hf'⟩, fun ⟨hi, hf⟩ ↦ ⟨i, hi, f, hf, rfl, rfl⟩⟩

/-- Specification of the greedy inner scan `bestMergeStep`: either no candidate improves on
`(dInit, aInit)` (`none`), or `some p` returns a valid candidate pair strictly improving the
spectrum `(dInit, aInit)`. -/
theorem bestMergeStep_spec (increaseWeight : Bool) (window n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dInit aInit : ℕ) :
    let res := bestMergeStep increaseWeight window n I D R dInit aInit
    match res.2.2 with
    | none =>
        res.1 = dInit ∧ res.2.1 = aInit ∧
          ∀ i ∈ preTransformableIndices n I,
            ∀ f ∈ mergeCandidateFrozen increaseWeight window n I D i,
              ¬ ImprovesSpectrum dInit aInit
                (rowMergedMinDist n I (insert (i, f) R))
                (rowMergedMinWeightCount n I (insert (i, f) R))
    | some p =>
        p.1 ∈ preTransformableIndices n I ∧
          p.2 ∈ mergeCandidateFrozen increaseWeight window n I D p.1 ∧
          ImprovesSpectrum dInit aInit res.1 res.2.1 ∧
          res.1 = rowMergedMinDist n I (insert p R) ∧
          res.2.1 = rowMergedMinWeightCount n I (insert p R) := by
  dsimp only [bestMergeStep]
  let ps := candidatePairsList increaseWeight window n I D
    ((preTransformableIndices n I).sort (· ≤ ·))
  have hps : ∀ p ∈ ps,
      p.1 ∈ preTransformableIndices n I ∧
        p.2 ∈ mergeCandidateFrozen increaseWeight window n I D p.1 := by
    intro p hp; rwa [mem_candidatePairsList_iff, Finset.mem_sort] at hp
  have hinv := foldl_evalCandidateStep_invariant (I := I) (R := R)
    (dInit := dInit) (aInit := aInit) ps hps (dInit, aInit, none) ⟨rfl, rfl⟩
  dsimp only at hinv
  cases hopt : (ps.foldl (evalCandidateStep n I R) (dInit, aInit, none)).2.2 with
  | none =>
    rw [hopt] at hinv
    refine ⟨hinv.1, hinv.2.1, fun i hi f hf ↦ hinv.2.2 (i, f) ?_⟩
    rw [mem_candidatePairsList_iff, Finset.mem_sort]; exact ⟨hi, hf⟩
  | some p =>
    rw [hopt] at hinv
    exact ⟨hinv.1.1, hinv.1.2, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

/-! ### Section III-B.3: Two-Phase Greedy Row-Merge Selection -/

private theorem card_frozenSet_sdiff_insert_lt {n : ℕ} {I D : Finset (Fin (2 ^ n))}
    {f : Fin (2 ^ n)} (hfI : f ∉ I) (hfD : f ∉ D) :
    (frozenSet I \ insert f D).card < (frozenSet I \ D).card := by
  have heq : frozenSet I \ insert f D = (frozenSet I \ D).erase f := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [heq]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨mem_frozenSet.mpr hfI, hfD⟩)

/-- Recursive state loop for two-phase windowed greedy row-merge selection over dynamic frozen
targets `D` and accumulated merge pairs `R`. -/
noncomputable def mergeRowsWindowedLoop (window n : ℕ) (I : Finset (Fin (2 ^ n)))
    (D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dStar aStar : ℕ) (increaseWeight : Bool) :
    Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  let step := bestMergeStep increaseWeight window n I D R dStar aStar
  if hImp : ImprovesSpectrum dStar aStar step.1 step.2.1 then
    match hopt : step.2.2 with
    | some p =>
      have hp : p.2 ∉ I ∧ p.1 < p.2 ∧ p.2 ∉ D := by
        have hspec := bestMergeStep_spec increaseWeight window n I D R dStar aStar
        dsimp only at hspec; rw [hopt] at hspec
        exact mem_mergeCandidateFrozen_subsequent_frozen hspec.2.1
      have _ := card_frozenSet_sdiff_insert_lt (I := I) hp.1 hp.2.2
      mergeRowsWindowedLoop window n I (insert p.2 D) (insert p R) step.1 step.2.1 increaseWeight
    | none => R
  else if hInc : increaseWeight = true then
    mergeRowsWindowedLoop window n I D R dStar aStar false
  else
    R
termination_by (if increaseWeight then 1 else 0, (frozenSet I \ D).card)
decreasing_by
  · exact Prod.Lex.right _ (card_frozenSet_sdiff_insert_lt hp.1 hp.2.2)
  · subst hInc; simp only [↓reduceIte]; exact Prod.Lex.left _ _ Nat.zero_lt_one

/-- Unfolding equation for `mergeRowsWindowedLoop`. -/
theorem mergeRowsWindowedLoop_eq (window n : ℕ) (I : Finset (Fin (2 ^ n)))
    (D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dStar aStar : ℕ) (increaseWeight : Bool) :
    mergeRowsWindowedLoop window n I D R dStar aStar increaseWeight =
      let step := bestMergeStep increaseWeight window n I D R dStar aStar
      if ImprovesSpectrum dStar aStar step.1 step.2.1 then
        match step.2.2 with
        | some p =>
          mergeRowsWindowedLoop window n I (insert p.2 D) (insert p R) step.1 step.2.1
            increaseWeight
        | none => R
      else if increaseWeight = true then
        mergeRowsWindowedLoop window n I D R dStar aStar false
      else
        R := by
  conv_lhs => rw [mergeRowsWindowedLoop]
  dsimp only
  split_ifs with hImp hInc
  · cases hopt : (bestMergeStep increaseWeight window n I D R dStar aStar).2.2 <;> rfl
  · rfl
  · rfl

/-- Windowed two-phase greedy row-merge selection algorithm: iteratively adds the candidate merge
pair $(i^*, f^*)$ maximizing the lexicographic improvement `ImprovesSpectrum` over candidate
windows of size `window`, switching from weight-increasing targets $\mathcal{F}_i^*$ to all
subsequent frozen targets $\mathcal{F}_i^* \cup \mathcal{F}_i^\circ$ once Phase 1 stalls. -/
noncomputable def mergeRowsWindowed (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  mergeRowsWindowedLoop window n I ∅ ∅ (rowMergedMinDist n I ∅)
    (rowMergedMinWeightCount n I ∅) true

theorem mergeRowsWindowed_def (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    mergeRowsWindowed window n I =
      mergeRowsWindowedLoop window n I ∅ ∅ (rowMergedMinDist n I ∅)
        (rowMergedMinWeightCount n I ∅) true := (rfl)

/-- Full two-phase greedy row-merge selection $\mathrm{merge\_rows}(\mathcal{I})$ exploring all
unused subsequent frozen candidates ($\mathrm{window} = 2^n$). -/
noncomputable def mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  mergeRowsWindowed (2 ^ n) n I

theorem mergeRows_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    mergeRows n I = mergeRowsWindowed (2 ^ n) n I := (rfl)

/-- Simplified two-phase greedy row-merge selection restricting each coset's candidate pool to its
two smallest unused frozen indices ($\mathrm{window} = 2$). -/
noncomputable def mergeRowsTwo (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  mergeRowsWindowed 2 n I

theorem mergeRowsTwo_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    mergeRowsTwo n I = mergeRowsWindowed 2 n I := (rfl)

/-- Recursive state loop for the unrepaired row-merge selection testing only
$A_{d_{\min}}^* < A_{d_{\min}}^{**}$ in its outer acceptance branch. -/
noncomputable def literalMergeRowsLoop (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dStar aStar : ℕ) (increaseWeight : Bool) :
    Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  let step := bestMergeStep increaseWeight (2 ^ n) n I D R dStar aStar
  if hLt : step.2.1 < aStar then
    match hopt : step.2.2 with
    | some p =>
      have hp : p.2 ∉ I ∧ p.1 < p.2 ∧ p.2 ∉ D := by
        have hspec := bestMergeStep_spec increaseWeight (2 ^ n) n I D R dStar aStar
        dsimp only at hspec; rw [hopt] at hspec
        exact mem_mergeCandidateFrozen_subsequent_frozen hspec.2.1
      have _ := card_frozenSet_sdiff_insert_lt (I := I) hp.1 hp.2.2
      literalMergeRowsLoop n I (insert p.2 D) (insert p R) step.1 step.2.1 increaseWeight
    | none => R
  else if hInc : increaseWeight = true then
    literalMergeRowsLoop n I D R step.1 step.2.1 false
  else
    R
termination_by (if increaseWeight then 1 else 0, (frozenSet I \ D).card)
decreasing_by
  · exact Prod.Lex.right _ (card_frozenSet_sdiff_insert_lt hp.1 hp.2.2)
  · subst hInc; simp only [↓reduceIte]; exact Prod.Lex.left _ _ Nat.zero_lt_one

/-- Unfolding equation for `literalMergeRowsLoop`. -/
theorem literalMergeRowsLoop_eq (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (dStar aStar : ℕ) (increaseWeight : Bool) :
    literalMergeRowsLoop n I D R dStar aStar increaseWeight =
      let step := bestMergeStep increaseWeight (2 ^ n) n I D R dStar aStar
      if step.2.1 < aStar then
        match step.2.2 with
        | some p =>
          literalMergeRowsLoop n I (insert p.2 D) (insert p R) step.1 step.2.1 increaseWeight
        | none => R
      else if increaseWeight = true then
        literalMergeRowsLoop n I D R step.1 step.2.1 false
      else
        R := by
  conv_lhs => rw [literalMergeRowsLoop]
  dsimp only
  split_ifs with hLt hInc
  · cases hopt : (bestMergeStep increaseWeight (2 ^ n) n I D R dStar aStar).2.2 <;> rfl
  · rfl
  · rfl

/-- Unrepaired row-merge selection using the literal outer acceptance condition
$A_{d_{\min}}^* < A_{d_{\min}}^{**}$ instead of `ImprovesSpectrum`. -/
noncomputable def literalMergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  literalMergeRowsLoop n I ∅ ∅ (rowMergedMinDist n I ∅)
    (rowMergedMinWeightCount n I ∅) true

theorem literalMergeRows_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    literalMergeRows n I =
      literalMergeRowsLoop n I ∅ ∅ (rowMergedMinDist n I ∅)
        (rowMergedMinWeightCount n I ∅) true := (rfl)

/-! ### Soundness, Monotonicity, and Local Optimality of `mergeRowsWindowed` -/

private theorem mergeRowsWindowedLoop_spec_aux (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    ∀ (k : ℕ) (D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
      (dStar aStar : ℕ) (increaseWeight : Bool),
      ValidRowMerges I R → DisjointFrozenTargets R → D = R.image Prod.snd →
      dStar = rowMergedMinDist n I R → aStar = rowMergedMinWeightCount n I R →
      (if increaseWeight then 1 else 0) * (2 ^ n + 1) + (frozenSet I \ D).card ≤ k →
      let ROut := mergeRowsWindowedLoop window n I D R dStar aStar increaseWeight
      ValidRowMerges I ROut ∧
        DisjointFrozenTargets ROut ∧
        ((rowMergedMinDist n I ROut = dStar ∧ rowMergedMinWeightCount n I ROut = aStar) ∨
          ImprovesSpectrum dStar aStar
            (rowMergedMinDist n I ROut) (rowMergedMinWeightCount n I ROut)) ∧
        ∀ i ∈ preTransformableIndices n I,
          ∀ f ∈ mergeCandidateFrozen false window n I (ROut.image Prod.snd) i,
            ¬ ImprovesSpectrum
              (rowMergedMinDist n I ROut) (rowMergedMinWeightCount n I ROut)
              (rowMergedMinDist n I (insert (i, f) ROut))
              (rowMergedMinWeightCount n I (insert (i, f) ROut))
  | 0, D, R, dStar, aStar, increaseWeight, hValid, hDisj, hD, hd, ha, hle => by
    have hinc : increaseWeight = false := by cases increaseWeight <;> simp at hle ⊢
    subst hinc
    rw [mergeRowsWindowedLoop]
    have hspec := bestMergeStep_spec false window n I D R dStar aStar
    dsimp only at hspec ⊢
    split_ifs with hImp hInc
    · cases hopt : (bestMergeStep false window n I D R dStar aStar).2.2 <;> rw [hopt] at hspec
      · rw [hspec.1, hspec.2.1] at hImp; exact (ImprovesSpectrum.irrefl _ _ hImp).elim
      · have hp := mem_mergeCandidateFrozen_subsequent_frozen hspec.2.1
        have hlt := card_frozenSet_sdiff_insert_lt (I := I) hp.1 hp.2.2
        omega
    · cases hInc
    · cases hopt : (bestMergeStep false window n I D R dStar aStar).2.2 <;> rw [hopt] at hspec
      · refine ⟨hValid, hDisj, Or.inl ⟨hd.symm, ha.symm⟩, ?_⟩
        rw [← hD, ← hd, ← ha]; exact hspec.2.2
      · exact (hImp hspec.2.2.1).elim
  | k + 1, D, R, dStar, aStar, increaseWeight, hValid, hDisj, hD, hd, ha, hle => by
    have hcard_le : (frozenSet I \ D).card ≤ 2 ^ n :=
      (Finset.card_le_univ _).trans (by simp)
    rw [mergeRowsWindowedLoop]
    have hspec := bestMergeStep_spec increaseWeight window n I D R dStar aStar
    dsimp only at hspec ⊢
    split_ifs with hImp hInc
    · cases hopt : (bestMergeStep increaseWeight window n I D R dStar aStar).2.2 with
      | none =>
        rw [hopt] at hspec; rw [hspec.1, hspec.2.1] at hImp
        exact (ImprovesSpectrum.irrefl _ _ hImp).elim
      | some p =>
        rw [hopt] at hspec
        have hpI : p.1 ∈ I :=
          minWeightIndices_subset n I
            (preTransformableIndices_subset_minWeightIndices n I hspec.1)
        have hpF := mem_mergeCandidateFrozen_subsequent_frozen hspec.2.1
        have hlt := card_frozenSet_sdiff_insert_lt (I := I) hpF.1 hpF.2.2
        have hValid' : ValidRowMerges I (insert p R) := by
          rw [validRowMerges_iff]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqR
          · exact ⟨hpI, hpF.1, hpF.2.1⟩
          · exact validRowMerges_iff.mp hValid q hqR
        have hDisj' : DisjointFrozenTargets (insert p R) := by
          rw [disjointFrozenTargets_iff]
          intro q₁ hq₁ q₂ hq₂ heq
          rcases Finset.mem_insert.mp hq₁ with rfl | hq₁R <;>
            rcases Finset.mem_insert.mp hq₂ with rfl | hq₂R
          · rfl
          · exact (hpF.2.2 (hD ▸ heq ▸ Finset.mem_image_of_mem Prod.snd hq₂R)).elim
          · exact (hpF.2.2 (hD ▸ heq.symm ▸ Finset.mem_image_of_mem Prod.snd hq₁R)).elim
          · exact disjointFrozenTargets_iff.mp hDisj q₁ hq₁R q₂ hq₂R heq
        have hD' : insert p.2 D = (insert p R).image Prod.snd := by rw [Finset.image_insert, hD]
        have hbound :
            (if increaseWeight then 1 else 0) * (2 ^ n + 1) +
              (frozenSet I \ insert p.2 D).card ≤ k := by omega
        have hsub := mergeRowsWindowedLoop_spec_aux window n I k (insert p.2 D) (insert p R)
          _ _ increaseWeight hValid' hDisj' hD' hspec.2.2.2.1 hspec.2.2.2.2 hbound
        dsimp only at hsub
        refine ⟨hsub.1, hsub.2.1, ?_, hsub.2.2.2⟩
        rcases hsub.2.2.1 with ⟨hd_eq, ha_eq⟩ | himp2
        · right; rwa [hd_eq, ha_eq]
        · exact Or.inr (hImp.trans himp2)
    · subst hInc
      have hbound : (if false then 1 else 0) * (2 ^ n + 1) + (frozenSet I \ D).card ≤ k := by
        simp only [↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, zero_add] at hle ⊢; omega
      exact mergeRowsWindowedLoop_spec_aux window n I k D R dStar aStar false
        hValid hDisj hD hd ha hbound
    · have hinc_false : increaseWeight = false := by
        cases increaseWeight; exacts [rfl, (hInc rfl).elim]
      subst hinc_false
      cases hopt : (bestMergeStep false window n I D R dStar aStar).2.2 <;> rw [hopt] at hspec
      · refine ⟨hValid, hDisj, Or.inl ⟨hd.symm, ha.symm⟩, ?_⟩
        rw [← hD, ← hd, ← ha]; exact hspec.2.2
      · exact (hImp hspec.2.2.1).elim

private theorem mergeRowsWindowedLoop_spec (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    let ROut := mergeRowsWindowed window n I
    ValidRowMerges I ROut ∧
      DisjointFrozenTargets ROut ∧
      ((rowMergedMinDist n I ROut = rowMergedMinDist n I ∅ ∧
          rowMergedMinWeightCount n I ROut = rowMergedMinWeightCount n I ∅) ∨
        ImprovesSpectrum (rowMergedMinDist n I ∅) (rowMergedMinWeightCount n I ∅)
          (rowMergedMinDist n I ROut) (rowMergedMinWeightCount n I ROut)) ∧
      ∀ i ∈ preTransformableIndices n I,
        ∀ f ∈ mergeCandidateFrozen false window n I (ROut.image Prod.snd) i,
          ¬ ImprovesSpectrum
            (rowMergedMinDist n I ROut) (rowMergedMinWeightCount n I ROut)
            (rowMergedMinDist n I (insert (i, f) ROut))
            (rowMergedMinWeightCount n I (insert (i, f) ROut)) :=
  mergeRowsWindowedLoop_spec_aux window n I _ ∅ ∅ _ _ true
    (validRowMerges_empty I) disjointFrozenTargets_empty (by simp) rfl rfl le_rfl

/-- `mergeRowsWindowed` always returns a valid set of row-merge pairs
$\mathcal{R} \subseteq \mathcal{I} \times \mathcal{F}$ with $i < d$. -/
theorem validRowMerges_mergeRowsWindowed (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    ValidRowMerges I (mergeRowsWindowed window n I) :=
  (mergeRowsWindowedLoop_spec window n I).1

/-- `mergeRows` always returns a valid set of row-merge pairs. -/
theorem validRowMerges_mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    ValidRowMerges I (mergeRows n I) :=
  validRowMerges_mergeRowsWindowed (2 ^ n) n I

/-- `mergeRowsTwo` always returns a valid set of row-merge pairs. -/
theorem validRowMerges_mergeRowsTwo (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    ValidRowMerges I (mergeRowsTwo n I) :=
  validRowMerges_mergeRowsWindowed 2 n I

/-- `mergeRowsWindowed` uses each dynamic frozen target at most once. -/
theorem disjointFrozenTargets_mergeRowsWindowed (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    DisjointFrozenTargets (mergeRowsWindowed window n I) :=
  (mergeRowsWindowedLoop_spec window n I).2.1

/-- `mergeRows` uses each dynamic frozen target at most once. -/
theorem disjointFrozenTargets_mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    DisjointFrozenTargets (mergeRows n I) :=
  disjointFrozenTargets_mergeRowsWindowed (2 ^ n) n I

/-- `mergeRowsTwo` uses each dynamic frozen target at most once. -/
theorem disjointFrozenTargets_mergeRowsTwo (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    DisjointFrozenTargets (mergeRowsTwo n I) :=
  disjointFrozenTargets_mergeRowsWindowed 2 n I

/-- The row-merged polar code produced by `mergeRowsWindowed` has dimension
$\lvert\mathcal{I}\rvert$ over $\mathbb{F}_2$. -/
theorem finrank_rowMergedPolarCode_mergeRowsWindowed (window n : ℕ)
    (I : Finset (Fin (2 ^ n))) :
    Module.finrank (ZMod 2) (rowMergedPolarCode n I (mergeRowsWindowed window n I)) = I.card :=
  finrank_rowMergedPolarCode (validRowMerges_mergeRowsWindowed window n I)

/-- The row-merged polar code produced by `mergeRows` has dimension $\lvert\mathcal{I}\rvert$ over
$\mathbb{F}_2$. -/
theorem finrank_rowMergedPolarCode_mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Module.finrank (ZMod 2) (rowMergedPolarCode n I (mergeRows n I)) = I.card :=
  finrank_rowMergedPolarCode (validRowMerges_mergeRows n I)

/-- The pre-transformation designed by `mergeRowsWindowed` requires $N_{\mathrm{XOR}} = 0$ binary
XOR operations across all dynamic frozen coordinates. -/
theorem totalDynamicFrozenXorCount_mergeRowsWindowed (window n : ℕ)
    (I : Finset (Fin (2 ^ n))) :
    totalDynamicFrozenXorCount I (rowMergeMatrix I (mergeRowsWindowed window n I)) = 0 :=
  totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero
    (disjointFrozenTargets_mergeRowsWindowed window n I)

/-- The pre-transformation designed by `mergeRows` requires $N_{\mathrm{XOR}} = 0$ binary XOR
operations across all dynamic frozen coordinates. -/
theorem totalDynamicFrozenXorCount_mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    totalDynamicFrozenXorCount I (rowMergeMatrix I (mergeRows n I)) = 0 :=
  totalDynamicFrozenXorCount_mergeRowsWindowed (2 ^ n) n I

/-- Lexicographic spectrum monotonicity of `mergeRowsWindowed`: the designed row-merges never
decrease $d_{\min}$ relative to the plain polar code $\mathcal{P}(\mathcal{I})$, and if $d_{\min}$
remains equal then $A_{d_{\min}}$ does not increase. -/
theorem spectrum_mono_mergeRowsWindowed (window n : ℕ) (I : Finset (Fin (2 ^ n))) :
    rowMergedMinDist n I ∅ ≤ rowMergedMinDist n I (mergeRowsWindowed window n I) ∧
      (rowMergedMinDist n I (mergeRowsWindowed window n I) = rowMergedMinDist n I ∅ →
        rowMergedMinWeightCount n I (mergeRowsWindowed window n I) ≤
          rowMergedMinWeightCount n I ∅) := by
  rcases (mergeRowsWindowedLoop_spec window n I).2.2.1 with ⟨hd, ha⟩ | himp
  · exact ⟨hd.ge, fun _ ↦ ha.le⟩
  · exact ⟨himp.le_dist, fun heq ↦ (himp.lt_count_of_eq_dist heq).le⟩

/-- Lexicographic spectrum monotonicity of `mergeRows`. -/
theorem spectrum_mono_mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    rowMergedMinDist n I ∅ ≤ rowMergedMinDist n I (mergeRows n I) ∧
      (rowMergedMinDist n I (mergeRows n I) = rowMergedMinDist n I ∅ →
        rowMergedMinWeightCount n I (mergeRows n I) ≤ rowMergedMinWeightCount n I ∅) :=
  spectrum_mono_mergeRowsWindowed (2 ^ n) n I

/-- The minimum distance of `rowMergedPolarCode n I (mergeRowsWindowed window n I)` is at least the
plain polar minimum row weight $w_{\min}(\mathcal{I})$. -/
theorem minRowWeight_le_rowMergedMinDist_mergeRowsWindowed (window n : ℕ)
    (I : Finset (Fin (2 ^ n))) :
    minRowWeight n I ≤ rowMergedMinDist n I (mergeRowsWindowed window n I) :=
  minRowWeight_le_rowMergedMinDist (validRowMerges_mergeRowsWindowed window n I)

/-- The minimum distance of `rowMergedPolarCode n I (mergeRows n I)` is at least
$w_{\min}(\mathcal{I})$. -/
theorem minRowWeight_le_rowMergedMinDist_mergeRows (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    minRowWeight n I ≤ rowMergedMinDist n I (mergeRows n I) :=
  minRowWeight_le_rowMergedMinDist (validRowMerges_mergeRows n I)

/-- Windowed single-pair local optimality at termination of `mergeRowsWindowed`: for the returned
set $\mathcal{R}$, no pre-transformable index $i \in \mathcal{I}_{w_{\min}}^*$ and candidate
$f \in \mathrm{mergeCandidateFrozen}(\mathrm{false}, \mathrm{window}, n, \mathcal{I},
\mathcal{D}, i)$ strictly improves $(d_{\min}, A_{d_{\min}})$. -/
theorem mergeRowsWindowed_locally_optimal (window n : ℕ) (I : Finset (Fin (2 ^ n)))
    {i f : Fin (2 ^ n)} (hi : i ∈ preTransformableIndices n I)
    (hf : f ∈ mergeCandidateFrozen false window n I
      ((mergeRowsWindowed window n I).image Prod.snd) i) :
    ¬ ImprovesSpectrum
      (rowMergedMinDist n I (mergeRowsWindowed window n I))
      (rowMergedMinWeightCount n I (mergeRowsWindowed window n I))
      (rowMergedMinDist n I (insert (i, f) (mergeRowsWindowed window n I)))
      (rowMergedMinWeightCount n I (insert (i, f) (mergeRowsWindowed window n I))) :=
  (mergeRowsWindowedLoop_spec window n I).2.2.2 i hi f hf

/-- Full single-pair local optimality of `mergeRows`: at the returned merge set
$\mathcal{R} = \mathrm{mergeRows}(n, \mathcal{I})$, no single additional merge $(i, f)$ with
$i \in \mathcal{I}_{w_{\min}}^*$ and unused subsequent frozen index
$f \in \{f \in \mathcal{F} \mid i < f\} \setminus \mathcal{R}.\mathrm{image}(\mathrm{snd})$
strictly improves $(d_{\min}, A_{d_{\min}})$. -/
theorem mergeRows_locally_optimal (n : ℕ) (I : Finset (Fin (2 ^ n))) {i f : Fin (2 ^ n)}
    (hi : i ∈ preTransformableIndices n I)
    (hf : f ∈ (frozenSet I).filter (fun f ↦ i < f) \ (mergeRows n I).image Prod.snd) :
    ¬ ImprovesSpectrum
      (rowMergedMinDist n I (mergeRows n I))
      (rowMergedMinWeightCount n I (mergeRows n I))
      (rowMergedMinDist n I (insert (i, f) (mergeRows n I)))
      (rowMergedMinWeightCount n I (insert (i, f) (mergeRows n I))) := by
  have hf_cand :
      f ∈ mergeCandidateFrozen false (2 ^ n) n I ((mergeRows n I).image Prod.snd) i := by
    rw [← List.mem_toFinset, toFinset_mergeCandidateFrozen_false_of_two_pow_le le_rfl]
    exact hf
  exact mergeRowsWindowed_locally_optimal (2 ^ n) n I hi hf_cand


end Papers.arxiv_2312_14749
