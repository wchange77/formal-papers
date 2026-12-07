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

public import PaperLib.InformationTheory.Coding.PolarCode.PartialOrder
public import Papers.arxiv_2312_14749.Defs

import Mathlib.Tactic.FinCases

/-!
# Polar Coset Framework, Minimum-Distance Invariance on Decreasing Profiles, and Code Designs

This module formalizes the theoretical coset framework of Section III-A (including Theorem 1),
the counterexample for the literal unguarded frozen-row complement formula, and the verified
decreasing rate-profile and row-merge designs of Examples 1–2 and Tables II and V from
`arXiv:2312.14749v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14749.ptpcCoset`, `Papers.arxiv_2312_14749.plainPolarCoset`,
  `Papers.arxiv_2312_14749.universalPolarCoset`, `Papers.arxiv_2312_14749.ptpcCosetWeightSet`,
  `Papers.arxiv_2312_14749.row_mul_polarTransformMatrix_eq_sum_support`:
  pre-transformed, plain, and universal polar cosets $\mathcal{P}_i(\mathcal{I}, T)$,
  $\mathcal{P}_i(\mathcal{I})$, $\mathcal{P}_i$, weight-restricted coset slices
  $\mathcal{P}_{i, w}(\mathcal{I}, T)$, and row-support expansions of $T G_{2^n}$.
* `Papers.arxiv_2312_14749.zero_notMem_ptpcCoset`,
  `Papers.arxiv_2312_14749.disjoint_ptpcCoset`,
  `Papers.arxiv_2312_14749.ptpcCode_coe_eq_singleton_zero_union_biUnion_ptpcCoset`,
  `Papers.arxiv_2312_14749.card_ptpcCoset`,
  `Papers.arxiv_2312_14749.weightDistribution_ptpcCode_eq_sum_ptpcCosetWeightSet`:
  coset partition of $\mathcal{P}(\mathcal{I}, T)$, coset cardinalities, and coset-wise
  decomposition of the positive-weight spectrum $A_w(\mathcal{P}(\mathcal{I}, T))$.
* `Papers.arxiv_2312_14749.hammingNorm_polarTransformRow_le_of_mem_universalPolarCoset`,
  `Papers.arxiv_2312_14749.ptpcCoset_subset_universalPolarCoset`,
  `Papers.arxiv_2312_14749.hammingNorm_ge_of_mem_ptpcCoset`,
  `Papers.arxiv_2312_14749.polarTransformRow_mem_plainPolarCoset`,
  `Papers.arxiv_2312_14749.minRowWeight_le_hammingMinDist_ptpcCode`:
  universal polar coset leader weight bound (Eq. `eq:UTPdmin`) and plain polar minimum-distance
  lower bound $w_{\min}(\mathcal{I}) \le d_{\min}(\mathcal{P}(\mathcal{I}, T))$
  (Eq. `eq:dmin lower bound`).
* `Papers.arxiv_2312_14749.mem_minWeightIndices_of_mem_ptpcCoset_lt_two_mul`,
  `Papers.arxiv_2312_14749.support_inter_minWeightIndices_nonempty_of_lt_two_mul`:
  localization of codewords of weight $< 2 w_{\min}$ to $\mathcal{I}_{w_{\min}}$ cosets and
  nonempty intersection $\mathrm{supp}(u) \cap \mathcal{I}_{w_{\min}} \neq \emptyset$.
* `Papers.arxiv_2312_14749.literalWeightNonIncreasingFrozen`,
  `Papers.arxiv_2312_14749.erratum1_literalWeightNonIncreasingFrozen_counterexample`:
  genuine $(16, 2)$ counterexample showing that the literal unguarded set
  $\mathcal{F} \setminus \mathcal{F}_i^*$ admits $f < i$ and breaks upper-triangularity.
* `hammingNorm_polarTransformRow_add_eq_minRowWeight_of_mem_nonPreTransformableIndices`,
  `Papers.arxiv_2312_14749.max_minWeightIndices_val_eq`,
  `Papers.arxiv_2312_14749.tail_subset_of_isDecreasingPolarSet`,
  `Papers.arxiv_2312_14749.polarTransformRow_mem_ptpcCode_of_tail_subset`,
  `Papers.arxiv_2312_14749.hammingMinDist_ptpcCode_eq_of_isDecreasingPolarSet`,
  `Papers.arxiv_2312_14749.hammingMinDist_rowMergedPolarCode_eq_of_isDecreasingPolarSet`:
  non-pre-transformable single-frozen-row weight invariance and Theorem 1 (`thm:dmin=wmin`)
  proving $d_{\min}(\mathcal{P}(\mathcal{I}, T)) = d_{\min}(\mathcal{P}(\mathcal{I}))$ for all
  decreasing rate-profiles.
* `Papers.arxiv_2312_14749.example1Profile`, `Papers.arxiv_2312_14749.example1RowMerges`,
  `Papers.arxiv_2312_14749.example2Profile`, `Papers.arxiv_2312_14749.example2RowMerges`:
  verified $\mathcal{C}(128, 60)$ and $\mathcal{C}(256, 75)$ decreasing rate-profiles and
  zero-XOR row-merge pre-transformations achieving $d_{\min} = 16$ and $d_{\min} = 32$.

## Source correspondence

* `sec_design.tex`: lines 1–71, 148–164
  (Eqs. `eq:UTPdmin`, `eq:dmin lower bound`, Theorem `thm:dmin=wmin`, Examples `ex:P60128` and
  `ex:P75256`)
* `sec_results.tex`: lines 52–122, 153–167
* `tables/row_merges.tex`: lines 1–14
* `tables/precoding_checks.tex`: line 10

## Formalization Notes

* `sec_design.tex:41`: writes $\mathcal{F}_i^\circ = \mathcal{F} \setminus \mathcal{F}_i^*$
  without excluding indices $f \le i$; `erratum1_literalWeightNonIncreasingFrozen_counterexample`
  exhibits a genuine rate-profile where $i \in \mathcal{I}_{w_{\min}}^*$ and $0 \in
  \mathcal{F} \setminus \mathcal{F}_i^*$ violate `ValidRowMerges` and upper-triangularity of $T$.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix TauCeti InformationTheory
open scoped BigOperators

/-! ### Section III-A.1: PTPC, Plain, and Universal Polar Cosets -/

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private theorem zmod_two_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

/-- Removing the initial interval $\mathbb{Z}_{i+1}$ from $\mathcal{I}$ selects precisely the
indices in $\mathcal{I}$ strictly greater than $i$. -/
theorem sdiff_finInitialInterval_succ_eq_filter_lt (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) :
    I \ finInitialInterval n (i.1 + 1) = I.filter (i < ·) := by
  ext h
  simp only [Finset.mem_sdiff, mem_finInitialInterval, Finset.mem_filter, Fin.lt_def,
    and_congr_right_iff]
  intro _
  omega

/-- Pre-transformed polar coset
$\mathcal{P}_i(\mathcal{I}, T) = \{(T G_{2^n})_i + \sum_{h \in H} (T G_{2^n})_h \mid
H \subseteq \mathcal{I} \setminus \mathbb{Z}_{i+1}\}$. -/
def ptpcCoset (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i : Fin (2 ^ n)) :
    Set (Fin (2 ^ n) → ZMod 2) :=
  {c | ∃ H ⊆ I \ finInitialInterval n (i.1 + 1),
    (T * polarTransformMatrix n).row i + ∑ h ∈ H, (T * polarTransformMatrix n).row h = c}

/-- Definitional expansion of `ptpcCoset`. -/
theorem ptpcCoset_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i : Fin (2 ^ n)) :
    ptpcCoset n I T i =
      {c | ∃ H ⊆ I \ finInitialInterval n (i.1 + 1),
        (T * polarTransformMatrix n).row i + ∑ h ∈ H, (T * polarTransformMatrix n).row h = c} :=
  (rfl)

/-- Membership in `ptpcCoset`. -/
@[simp, grind =] theorem mem_ptpcCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} {i : Fin (2 ^ n)}
    {c : Fin (2 ^ n) → ZMod 2} :
    c ∈ ptpcCoset n I T i ↔
      ∃ H ⊆ I \ finInitialInterval n (i.1 + 1),
        (T * polarTransformMatrix n).row i + ∑ h ∈ H, (T * polarTransformMatrix n).row h = c :=
  Iff.rfl

/-- Characterization of `ptpcCoset` using the filtered tail `I.filter (i < ·)`. -/
theorem mem_ptpcCoset_iff_filter_lt {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} {i : Fin (2 ^ n)}
    {c : Fin (2 ^ n) → ZMod 2} :
    c ∈ ptpcCoset n I T i ↔
      ∃ H ⊆ I.filter (i < ·),
        (T * polarTransformMatrix n).row i + ∑ h ∈ H, (T * polarTransformMatrix n).row h = c := by
  rw [mem_ptpcCoset, sdiff_finInitialInterval_succ_eq_filter_lt]

/-- Plain polar coset $\mathcal{P}_i(\mathcal{I}) = \mathcal{P}_i(\mathcal{I}, I_{2^n})$. -/
def plainPolarCoset (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    Set (Fin (2 ^ n) → ZMod 2) :=
  ptpcCoset n I 1 i

/-- Definitional expansion of `plainPolarCoset`. -/
theorem plainPolarCoset_def (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    plainPolarCoset n I i = ptpcCoset n I 1 i := (rfl)

/-- Membership in `plainPolarCoset` in terms of rows $g_h$ of $G_{2^n}$. -/
@[simp, grind =] theorem mem_plainPolarCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {i : Fin (2 ^ n)} {c : Fin (2 ^ n) → ZMod 2} :
    c ∈ plainPolarCoset n I i ↔
      ∃ H ⊆ I \ finInitialInterval n (i.1 + 1),
        polarTransformRow n i + ∑ h ∈ H, polarTransformRow n h = c := by
  rw [plainPolarCoset_def, mem_ptpcCoset, Matrix.one_mul]
  simp only [← polarTransformRow_def]

/-- Universal polar coset
$\mathcal{P}_i = \mathcal{P}_i(\mathbb{Z}_{2^n}, I_{2^n})$. -/
def universalPolarCoset (n : ℕ) (i : Fin (2 ^ n)) : Set (Fin (2 ^ n) → ZMod 2) :=
  ptpcCoset n Finset.univ 1 i

/-- Definitional expansion of `universalPolarCoset`. -/
theorem universalPolarCoset_def (n : ℕ) (i : Fin (2 ^ n)) :
    universalPolarCoset n i = ptpcCoset n Finset.univ 1 i := (rfl)

/-- `universalPolarCoset` agrees with `plainPolarCoset` on the full channel set. -/
theorem universalPolarCoset_eq_plainPolarCoset (n : ℕ) (i : Fin (2 ^ n)) :
    universalPolarCoset n i = plainPolarCoset n Finset.univ i := (rfl)

/-- Membership in `universalPolarCoset` as $g_i + \sum_{h \in H} g_h$ with $H \subseteq
\mathbb{Z}_{i+1:2^n}$. -/
@[simp, grind =] theorem mem_universalPolarCoset {n : ℕ} {i : Fin (2 ^ n)}
    {c : Fin (2 ^ n) → ZMod 2} :
    c ∈ universalPolarCoset n i ↔
      ∃ H : Finset (Fin (2 ^ n)), (∀ h ∈ H, i < h) ∧
        polarTransformRow n i + ∑ h ∈ H, polarTransformRow n h = c := by
  rw [universalPolarCoset_eq_plainPolarCoset, mem_plainPolarCoset,
    sdiff_finInitialInterval_succ_eq_filter_lt]
  refine exists_congr fun H ↦ and_congr ?_ Iff.rfl
  simp [Finset.subset_iff]

/-- Weight-$w$ slice $\mathcal{P}_{i, w}(\mathcal{I}, T) = \{c \in \mathcal{P}_i(\mathcal{I}, T)
\mid \mathrm{wt}(c) = w\}$ of the $i$-th PTPC coset. -/
def ptpcCosetWeightSet (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i : Fin (2 ^ n)) (w : ℕ) :
    Set (Fin (2 ^ n) → ZMod 2) :=
  {c ∈ ptpcCoset n I T i | hammingNorm c = w}

/-- Definitional expansion of `ptpcCosetWeightSet`. -/
theorem ptpcCosetWeightSet_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i : Fin (2 ^ n)) (w : ℕ) :
    ptpcCosetWeightSet n I T i w = {c ∈ ptpcCoset n I T i | hammingNorm c = w} := (rfl)

/-- Membership in `ptpcCosetWeightSet`. -/
@[simp, grind =] theorem mem_ptpcCosetWeightSet {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} {i : Fin (2 ^ n)} {w : ℕ}
    {c : Fin (2 ^ n) → ZMod 2} :
    c ∈ ptpcCosetWeightSet n I T i w ↔ c ∈ ptpcCoset n I T i ∧ hammingNorm c = w := Iff.rfl

/-- Vector-matrix polar encoding expands over the support $\{h \mid u_h = 1\}$ into polar rows
$g_h$. -/
theorem vecMul_polarTransformMatrix_eq_sum_support {n : ℕ} (u : Fin (2 ^ n) → ZMod 2) :
    u ᵥ* polarTransformMatrix n =
      ∑ h ∈ Finset.univ.filter (fun h ↦ u h = 1), polarTransformRow n h := by
  ext j
  simp only [vecMul, dotProduct, Finset.sum_apply, polarTransformRow_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (u h) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Row $k$ of $T G_{2^n}$ equals the sum of polar rows $g_h$ over the support of row $k$ of $T$:
$(T G_{2^n})_k = \sum_{h : T_{k, h} = 1} g_h$. -/
theorem row_mul_polarTransformMatrix_eq_sum_support {n : ℕ}
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (k : Fin (2 ^ n)) :
    (T * polarTransformMatrix n).row k =
      ∑ h ∈ Finset.univ.filter (fun h ↦ T k h = 1), polarTransformRow n h := by
  have h := vecMul_polarTransformMatrix_eq_sum_support (T.row k)
  have hrow : (T * polarTransformMatrix n).row k = T.row k ᵥ* polarTransformMatrix n := by
    ext j; rfl
  rw [hrow, h]; rfl

/-- For an upper-triangular matrix $T$, the support of row $h$ of $T$ is disjoint from the initial
interval $\mathbb{Z}_h$. -/
theorem support_row_inter_finInitialInterval_eq_empty {n : ℕ}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : T.IsUpperTriangular)
    (h : Fin (2 ^ n)) :
    (Finset.univ.filter fun j ↦ T h j = 1) ∩ finInitialInterval n h.1 = ∅ := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_finInitialInterval, Finset.notMem_empty, iff_false, not_and]
  intro h1 hlt
  have hjh : j < h := hlt
  exact zero_ne_one ((hT hjh).symm.trans h1)

/-! ### Section III-A.2: Coset Partition, Cardinality, and Positive-Weight Spectrum -/

private def msgSupport {n : ℕ} (I : Finset (Fin (2 ^ n))) (m : I → ZMod 2) :
    Finset (Fin (2 ^ n)) :=
  I.filter fun k ↦ rateProfileVec I m k = 1

private def subsetMsg {n : ℕ} (I S : Finset (Fin (2 ^ n))) : I → ZMod 2 :=
  fun r ↦ if r.1 ∈ S then 1 else 0

private theorem msgSupport_eq_empty_iff {n : ℕ} {I : Finset (Fin (2 ^ n))} {m : I → ZMod 2} :
    msgSupport I m = ∅ ↔ m = 0 := by
  constructor
  · intro hemp
    ext r
    by_contra hne
    have h1 : m r = 1 := (zmod_two_ne_zero_iff_eq_one (m r)).mp hne
    have hmem : r.1 ∈ msgSupport I m :=
      Finset.mem_filter.mpr ⟨r.2, by simpa [r.2] using h1⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro rfl
    ext k
    simp [msgSupport]

private theorem msgSupport_subsetMsg {n : ℕ} {I S : Finset (Fin (2 ^ n))} (hS : S ⊆ I) :
    msgSupport I (subsetMsg I S) = S := by
  ext k
  simp only [msgSupport, Finset.mem_filter]
  constructor
  · rintro ⟨hkI, hval⟩
    rw [rateProfileVec_apply_mem I _ hkI] at hval
    simp only [subsetMsg, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hval
    exact hval
  · intro hkS
    have hkI : k ∈ I := hS hkS
    refine ⟨hkI, ?_⟩
    rw [rateProfileVec_apply_mem I _ hkI]
    simp [subsetMsg, hkS]

private theorem encode_eq_sum_msgSupport {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (m : I → ZMod 2) :
    ptpcPreTransform I T m ᵥ* polarTransformMatrix n =
      ∑ k ∈ msgSupport I m, (T * polarTransformMatrix n).row k := by
  rw [← vecMul_ptpcGeneratorMatrix]
  ext j
  simp only [vecMul, dotProduct, ptpcGeneratorMatrix_apply, Finset.sum_apply, Matrix.row_apply]
  have h1 : ∑ r : I, m r * (T * polarTransformMatrix n) r.1 j =
      ∑ k ∈ I, rateProfileVec I m k * (T * polarTransformMatrix n) k j := by
    calc
      ∑ r : I, m r * (T * polarTransformMatrix n) r.1 j
        = ∑ r ∈ I.attach, rateProfileVec I m r.1 * (T * polarTransformMatrix n) r.1 j := by
          rw [Finset.univ_eq_attach]; exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
      _ = ∑ k ∈ I, rateProfileVec I m k * (T * polarTransformMatrix n) k j :=
          Finset.sum_attach I fun k ↦ rateProfileVec I m k * (T * polarTransformMatrix n) k j
  rw [h1, msgSupport, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (rateProfileVec I m k) with h0 | h1v
  · simp [h0]
  · simp [h1v]

private theorem encode_subsetMsg {n : ℕ} {I S : Finset (Fin (2 ^ n))}
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (hS : S ⊆ I) :
    ptpcPreTransform I T (subsetMsg I S) ᵥ* polarTransformMatrix n =
      ∑ k ∈ S, (T * polarTransformMatrix n).row k := by
  rw [encode_eq_sum_msgSupport, msgSupport_subsetMsg hS]

private theorem sum_row_injOn_powerset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {S₁ S₂ : Finset (Fin (2 ^ n))} (hS₁ : S₁ ⊆ I) (hS₂ : S₂ ⊆ I)
    (heq : ∑ k ∈ S₁, (T * polarTransformMatrix n).row k =
      ∑ k ∈ S₂, (T * polarTransformMatrix n).row k) :
    S₁ = S₂ := by
  rw [← encode_subsetMsg T hS₁, ← encode_subsetMsg T hS₂] at heq
  have hmsg : subsetMsg I S₁ = subsetMsg I S₂ := ptpcEncode_injective hT heq
  rw [← msgSupport_subsetMsg hS₁, ← msgSupport_subsetMsg hS₂, hmsg]

private def ptpcCosetFinset (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i : Fin (2 ^ n)) :
    Finset (Fin (2 ^ n) → ZMod 2) := by
  classical
  exact (I.filter (i < ·)).powerset.image fun H ↦
    (T * polarTransformMatrix n).row i + ∑ h ∈ H, (T * polarTransformMatrix n).row h

private theorem coe_ptpcCosetFinset (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i : Fin (2 ^ n)) :
    (ptpcCosetFinset n I T i : Set (Fin (2 ^ n) → ZMod 2)) = ptpcCoset n I T i := by
  classical
  ext c
  rw [Finset.mem_coe, mem_ptpcCoset_iff_filter_lt]
  simp [ptpcCosetFinset]

private theorem natCard_coe_finset {α : Type*} (s : Finset α) :
    Nat.card (s : Set α) = s.card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe s

/-- Every codeword in $\mathcal{P}_i(\mathcal{I}, T)$ for $i \in \mathcal{I}$ belongs to
$\mathcal{P}(\mathcal{I}, T)$. -/
theorem ptpcCoset_subset_ptpcCode {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} {i : Fin (2 ^ n)} (hi : i ∈ I) :
    ptpcCoset n I T i ⊆ (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)) := by
  intro c hc
  rw [mem_ptpcCoset_iff_filter_lt] at hc
  obtain ⟨H, hH, rfl⟩ := hc
  have hsub : insert i H ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi, hH.trans (Finset.filter_subset _ _)⟩
  have hiH : i ∉ H := fun hmem ↦ lt_irrefl i (Finset.mem_filter.mp (hH hmem)).2
  rw [SetLike.mem_coe, mem_ptpcCode_iff]
  exact ⟨subsetMsg I (insert i H), by
    rw [encode_subsetMsg T hsub, Finset.sum_insert hiH]⟩

private theorem encode_mem_ptpcCoset_min {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} {m : I → ZMod 2}
    (hS : (msgSupport I m).Nonempty) :
    ptpcPreTransform I T m ᵥ* polarTransformMatrix n ∈
      ptpcCoset n I T ((msgSupport I m).min' hS) := by
  let i := (msgSupport I m).min' hS
  have hiS : i ∈ msgSupport I m := Finset.min'_mem _ hS
  rw [mem_ptpcCoset_iff_filter_lt]
  refine ⟨(msgSupport I m).erase i, ?_, ?_⟩
  · intro h hh
    rw [Finset.mem_erase] at hh
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp hh.2).1,
      lt_of_le_of_ne (Finset.min'_le _ h hh.2) hh.1.symm⟩
  · rw [encode_eq_sum_msgSupport, ← Finset.sum_insert (Finset.notMem_erase i _),
      Finset.insert_erase hiS]

/-- Under `IsPreTransformMatrix I T`, the zero codeword does not belong to any information coset
$\mathcal{P}_i(\mathcal{I}, T)$ ($i \in \mathcal{I}$). -/
theorem zero_notMem_ptpcCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i : Fin (2 ^ n)} (hi : i ∈ I) :
    (0 : Fin (2 ^ n) → ZMod 2) ∉ ptpcCoset n I T i := by
  rw [mem_ptpcCoset_iff_filter_lt]
  rintro ⟨H, hH, heq⟩
  have hiH : i ∉ H := fun hmem ↦ lt_irrefl i (Finset.mem_filter.mp (hH hmem)).2
  have hsub : insert i H ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi, hH.trans (Finset.filter_subset _ _)⟩
  rw [← Finset.sum_insert hiH] at heq
  have hsum0 : (0 : Fin (2 ^ n) → ZMod 2) =
      ∑ k ∈ (∅ : Finset (Fin (2 ^ n))), (T * polarTransformMatrix n).row k := by simp
  rw [hsum0] at heq
  have hemp := sum_row_injOn_powerset hT hsub (Finset.empty_subset I) heq
  exact Finset.insert_ne_empty i H hemp

/-- Under `IsPreTransformMatrix I T`, distinct information indices $i \neq j$ in $\mathcal{I}$
yield disjoint PTPC cosets $\mathcal{P}_i(\mathcal{I}, T)$ and $\mathcal{P}_j(\mathcal{I}, T)$. -/
theorem disjoint_ptpcCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i j : Fin (2 ^ n)} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    Disjoint (ptpcCoset n I T i) (ptpcCoset n I T j) := by
  rw [Set.disjoint_left]
  intro c hci hcj
  rw [mem_ptpcCoset_iff_filter_lt] at hci hcj
  obtain ⟨H₁, hH₁, rfl⟩ := hci
  obtain ⟨H₂, hH₂, heq⟩ := hcj
  have hiH₁ : i ∉ H₁ := fun hmem ↦ lt_irrefl i (Finset.mem_filter.mp (hH₁ hmem)).2
  have hjH₂ : j ∉ H₂ := fun hmem ↦ lt_irrefl j (Finset.mem_filter.mp (hH₂ hmem)).2
  have hsub₁ : insert i H₁ ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi, hH₁.trans (Finset.filter_subset _ _)⟩
  have hsub₂ : insert j H₂ ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hj, hH₂.trans (Finset.filter_subset _ _)⟩
  rw [← Finset.sum_insert hiH₁, ← Finset.sum_insert hjH₂] at heq
  have hins : insert i H₁ = insert j H₂ := sum_row_injOn_powerset hT hsub₁ hsub₂ heq.symm
  have hij_le : i ≤ j := by
    have hj_mem : j ∈ insert i H₁ := hins ▸ Finset.mem_insert_self j H₂
    rcases Finset.mem_insert.mp hj_mem with rfl | hj₁
    · exact le_rfl
    · exact (Finset.mem_filter.mp (hH₁ hj₁)).2.le
  have hji_le : j ≤ i := by
    have hi_mem : i ∈ insert j H₂ := hins ▸ Finset.mem_insert_self i H₁
    rcases Finset.mem_insert.mp hi_mem with rfl | hi₂
    · exact le_rfl
    · exact (Finset.mem_filter.mp (hH₂ hi₂)).2.le
  exact hij (le_antisymm hij_le hji_le)

/-- Coset decomposition of a pre-transformed polar code:
$\mathcal{P}(\mathcal{I}, T) = \{0\} \cup \bigcup_{i \in \mathcal{I}}
\mathcal{P}_i(\mathcal{I}, T)$. -/
theorem ptpcCode_coe_eq_singleton_zero_union_biUnion_ptpcCoset (n : ℕ)
    (I : Finset (Fin (2 ^ n))) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)) =
      {0} ∪ ⋃ i ∈ I, ptpcCoset n I T i := by
  ext c
  simp only [SetLike.mem_coe, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
  constructor
  · intro hc
    obtain ⟨m, rfl⟩ := mem_ptpcCode_iff.mp hc
    by_cases hm : m = 0
    · subst hm; left; simp [ptpcPreTransform_def]
    · right
      have hS : (msgSupport I m).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt msgSupport_eq_empty_iff.mp hm)
      exact ⟨(msgSupport I m).min' hS,
        (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1, encode_mem_ptpcCoset_min hS⟩
  · rintro (rfl | ⟨i, hi, hci⟩)
    · exact (ptpcCode n I T).zero_mem
    · exact ptpcCoset_subset_ptpcCode hi hci

/-- Under `IsPreTransformMatrix I T` and $i \in \mathcal{I}$, the coset
$\mathcal{P}_i(\mathcal{I}, T)$ has cardinality
$2^{\lvert\{h \in \mathcal{I} \mid i < h\}\rvert}$. -/
theorem card_ptpcCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i : Fin (2 ^ n)} (hi : i ∈ I) :
    Nat.card (ptpcCoset n I T i) = 2 ^ (I.filter (i < ·)).card := by
  classical
  rw [← coe_ptpcCosetFinset, natCard_coe_finset]
  change ((I.filter (i < ·)).powerset.image
    (fun H ↦ (T * polarTransformMatrix n).row i +
      ∑ h ∈ H, (T * polarTransformMatrix n).row h)).card = _
  rw [Finset.card_image_of_injOn, Finset.card_powerset]
  intro H₁ hH₁ H₂ hH₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hH₁ hH₂
  have hiH₁ : i ∉ H₁ := fun hmem ↦ lt_irrefl i (Finset.mem_filter.mp (hH₁ hmem)).2
  have hiH₂ : i ∉ H₂ := fun hmem ↦ lt_irrefl i (Finset.mem_filter.mp (hH₂ hmem)).2
  have hsub₁ : insert i H₁ ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi, hH₁.trans (Finset.filter_subset _ _)⟩
  have hsub₂ : insert i H₂ ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi, hH₂.trans (Finset.filter_subset _ _)⟩
  dsimp only at heq
  rw [← Finset.sum_insert hiH₁, ← Finset.sum_insert hiH₂] at heq
  have hins := sum_row_injOn_powerset hT hsub₁ hsub₂ heq
  rw [← Finset.erase_insert hiH₁, ← Finset.erase_insert hiH₂, hins]

/-- For positive weight $w > 0$ and `IsPreTransformMatrix I T`, the weight spectrum entry
$A_w(\mathcal{P}(\mathcal{I}, T))$ decomposes as the sum of coset slice sizes
$\sum_{i \in \mathcal{I}} \lvert\mathcal{P}_{i, w}(\mathcal{I}, T)\rvert$. -/
theorem weightDistribution_ptpcCode_eq_sum_ptpcCosetWeightSet {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}
    (hT : IsPreTransformMatrix I T) {w : ℕ} (hw : 0 < w) :
    (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution w =
      ∑ i ∈ I, Nat.card (ptpcCosetWeightSet n I T i w) := by
  classical
  rw [weightDistribution_linearCode_eq_card_filter]
  let sliceFinset : Fin (2 ^ n) → Finset (Fin (2 ^ n) → ZMod 2) := fun i ↦
    (ptpcCosetFinset n I T i).filter fun c ↦ hammingNorm c = w
  have hcoe_slice : ∀ i, (sliceFinset i : Set (Fin (2 ^ n) → ZMod 2)) =
      ptpcCosetWeightSet n I T i w := fun i ↦ by
    ext c
    simp [sliceFinset, ← coe_ptpcCosetFinset]
  have hcard_slice : ∀ i, Nat.card (ptpcCosetWeightSet n I T i w) = (sliceFinset i).card :=
    fun i ↦ by rw [← hcoe_slice i, natCard_coe_finset]
  have hfilter_eq :
      ((Set.toFinite (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2))).toFinset.filter
        fun c ↦ hammingNorm c = w) = I.biUnion sliceFinset := by
    ext c
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_biUnion, sliceFinset]
    rw [ptpcCode_coe_eq_singleton_zero_union_biUnion_ptpcCoset]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
      ← coe_ptpcCosetFinset, Finset.mem_coe]
    constructor
    · rintro ⟨rfl | ⟨i, hi, hci⟩, hcw⟩
      · rw [hammingNorm_zero] at hcw; omega
      · exact ⟨i, hi, hci, hcw⟩
    · rintro ⟨i, hi, hci, hcw⟩
      exact ⟨Or.inr ⟨i, hi, hci⟩, hcw⟩
  rw [hfilter_eq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ (hcard_slice i).symm
  · intro i hi j hj hij
    change Disjoint (sliceFinset i) (sliceFinset j)
    rw [← Finset.disjoint_coe, hcoe_slice i, hcoe_slice j]
    exact (disjoint_ptpcCoset hT hi hj hij).mono
      (fun _ hc ↦ hc.1) (fun _ hc ↦ hc.1)

/-! ### Section III-A.3: Universal Polar Coset Bound and Minimum-Distance Lower Bound -/

/-- Universal polar coset leader bound (Eq. `eq:UTPdmin`): every codeword in the universal polar
coset $\mathcal{P}_i$ has Hamming weight at least $\mathrm{wt}(g_i)$. -/
theorem hammingNorm_polarTransformRow_le_of_mem_universalPolarCoset {n : ℕ} {i : Fin (2 ^ n)}
    {c : Fin (2 ^ n) → ZMod 2} (hc : c ∈ universalPolarCoset n i) :
    hammingNorm (polarTransformRow n i) ≤ hammingNorm c := by
  rw [mem_universalPolarCoset] at hc
  obtain ⟨H, hH, rfl⟩ := hc
  rw [hammingNorm_polarTransformRow]
  exact hammingNorm_polarTransformRow_add_sum_ge hH

private theorem ptpcPreTransform_min_active {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {m : I → ZMod 2} {i : Fin (2 ^ n)} (hi : i ∈ msgSupport I m)
    (hmin : ∀ k ∈ msgSupport I m, i ≤ k) :
    ptpcPreTransform I T m i = 1 ∧ ∀ k < i, ptpcPreTransform I T m k = 0 := by
  have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
  have hvi : rateProfileVec I m i = 1 := (Finset.mem_filter.mp hi).2
  have hvk_zero : ∀ r < i, rateProfileVec I m r = 0 := fun r hri ↦ by
    by_cases hrI : r ∈ I
    · by_contra hne
      have h1 : rateProfileVec I m r = 1 :=
        (zmod_two_ne_zero_iff_eq_one _).mp hne
      exact not_le_of_gt hri (hmin r (Finset.mem_filter.mpr ⟨hrI, h1⟩))
    · exact rateProfileVec_apply_notMem I m hrI
  constructor
  · rw [ptpcPreTransform_apply, Finset.sum_eq_single i]
    · rw [hvi, hT.diag_eq_one hiI, mul_one]
    · intro r _ hri
      rcases lt_or_gt_of_ne hri with hlt | hgt
      · rw [hvk_zero r hlt, zero_mul]
      · rw [hT.apply_eq_zero_of_lt hgt, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  · intro k hki
    rw [ptpcPreTransform_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases lt_or_ge r i with hlt | hge
    · rw [hvk_zero r hlt, zero_mul]
    · rw [hT.apply_eq_zero_of_lt (hki.trans_le hge), mul_zero]

/-- Under `IsPreTransformMatrix I T` and $i \in \mathcal{I}$, the pre-transformed coset
$\mathcal{P}_i(\mathcal{I}, T)$ is contained in the universal polar coset $\mathcal{P}_i$. -/
theorem ptpcCoset_subset_universalPolarCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i : Fin (2 ^ n)} (hi : i ∈ I) :
    ptpcCoset n I T i ⊆ universalPolarCoset n i := by
  intro c hc
  rw [mem_ptpcCoset_iff_filter_lt] at hc
  obtain ⟨H, hH, rfl⟩ := hc
  have hiH : i ∉ H := fun hmem ↦ lt_irrefl i (Finset.mem_filter.mp (hH hmem)).2
  have hsub : insert i H ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi, hH.trans (Finset.filter_subset _ _)⟩
  let m := subsetMsg I (insert i H)
  have hsupp : msgSupport I m = insert i H := msgSupport_subsetMsg hsub
  have hi_supp : i ∈ msgSupport I m := hsupp ▸ Finset.mem_insert_self i H
  have hmin : ∀ k ∈ msgSupport I m, i ≤ k := by
    intro k hk
    rw [hsupp] at hk
    rcases Finset.mem_insert.mp hk with rfl | hkH
    · exact le_rfl
    · exact (Finset.mem_filter.mp (hH hkH)).2.le
  obtain ⟨hui, huk⟩ := ptpcPreTransform_min_active hT hi_supp hmin
  let u := ptpcPreTransform I T m
  have henc : u ᵥ* polarTransformMatrix n =
      (T * polarTransformMatrix n).row i + ∑ h ∈ H, (T * polarTransformMatrix n).row h := by
    rw [encode_subsetMsg T hsub, Finset.sum_insert hiH]
  rw [← henc, vecMul_polarTransformMatrix_eq_sum_support, mem_universalPolarCoset]
  let U := Finset.univ.filter fun h ↦ u h = 1
  have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
  refine ⟨U.erase i, ?_, ?_⟩
  · intro h hh
    rw [Finset.mem_erase] at hh
    have hu1 : u h = 1 := (Finset.mem_filter.mp hh.2).2
    by_contra hnotlt
    rcases lt_or_eq_of_le (not_lt.mp hnotlt) with hlt | heq
    · exact zero_ne_one ((huk h hlt).symm.trans hu1)
    · exact hh.1 heq
  · rw [← Finset.sum_insert (Finset.notMem_erase i U), Finset.insert_erase hiU]

/-- Every plain polar coset $\mathcal{P}_i(\mathcal{I})$ is contained in the universal polar coset
$\mathcal{P}_i$. -/
theorem plainPolarCoset_subset_universalPolarCoset (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) :
    plainPolarCoset n I i ⊆ universalPolarCoset n i := by
  intro c hc
  rw [mem_plainPolarCoset, sdiff_finInitialInterval_succ_eq_filter_lt] at hc
  obtain ⟨H, hH, rfl⟩ := hc
  rw [mem_universalPolarCoset]
  exact ⟨H, fun h hh ↦ (Finset.mem_filter.mp (hH hh)).2, rfl⟩

/-- Under `IsPreTransformMatrix I T` and $i \in \mathcal{I}$, every codeword $c \in
\mathcal{P}_i(\mathcal{I}, T)$ has Hamming weight at least $\mathrm{wt}(g_i)$. -/
theorem hammingNorm_ge_of_mem_ptpcCoset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i : Fin (2 ^ n)} (hi : i ∈ I) {c : Fin (2 ^ n) → ZMod 2}
    (hc : c ∈ ptpcCoset n I T i) :
    hammingNorm (polarTransformRow n i) ≤ hammingNorm c :=
  hammingNorm_polarTransformRow_le_of_mem_universalPolarCoset
    (ptpcCoset_subset_universalPolarCoset hT hi hc)

/-- The coset leader $g_i$ belongs to the plain polar coset $\mathcal{P}_i(\mathcal{I})$. -/
theorem polarTransformRow_mem_plainPolarCoset (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) :
    polarTransformRow n i ∈ plainPolarCoset n I i := by
  rw [mem_plainPolarCoset]
  exact ⟨∅, Finset.empty_subset _, by simp⟩

/-- Plain polar minimum-distance lower bound (Eq. `eq:dmin lower bound`): for any valid
pre-transformation matrix $T$, $w_{\min}(\mathcal{I}) \le d_{\min}(\mathcal{P}(\mathcal{I}, T))$. -/
theorem minRowWeight_le_hammingMinDist_ptpcCode {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T) :
    minRowWeight n I ≤ Set.hammingMinDist (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [minRowWeight_empty]; exact Nat.zero_le _
  · rw [hammingMinDist_ptpcCode_eq_inf'_messages hT hI]
    refine Finset.le_inf' _ _ fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hS : (msgSupport I m).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt msgSupport_eq_empty_iff.mp hm0)
    have hi : (msgSupport I m).min' hS ∈ I :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1
    exact (minRowWeight_le_hammingNorm hi).trans
      (hammingNorm_ge_of_mem_ptpcCoset hT hi (encode_mem_ptpcCoset_min hS))

/-! ### Section III-A.4: Low-Weight Coset Localization and Support Intersection -/

/-- Any codeword $c \in \mathcal{P}_i(\mathcal{I}, T)$ ($i \in \mathcal{I}$) of Hamming weight
strictly below $2 w_{\min}(\mathcal{I})$ satisfies $w_{\min}(\mathcal{I}) \le \mathrm{wt}(c)$ and
must originate in a minimum-weight coset $i \in \mathcal{I}_{w_{\min}}$. -/
theorem mem_minWeightIndices_of_mem_ptpcCoset_lt_two_mul {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i : Fin (2 ^ n)} (hi : i ∈ I) {c : Fin (2 ^ n) → ZMod 2}
    (hc : c ∈ ptpcCoset n I T i) (hlt : hammingNorm c < 2 * minRowWeight n I) :
    i ∈ minWeightIndices n I ∧ minRowWeight n I ≤ hammingNorm c := by
  have hgi_le : hammingNorm (polarTransformRow n i) ≤ hammingNorm c :=
    hammingNorm_ge_of_mem_ptpcCoset hT hi hc
  have hw_le_gi : minRowWeight n I ≤ hammingNorm (polarTransformRow n i) :=
    minRowWeight_le_hammingNorm hi
  refine ⟨?_, hw_le_gi.trans hgi_le⟩
  obtain ⟨j, _, hj_eq⟩ :=
    Finset.exists_mem_eq_inf' ⟨i, hi⟩ (fun k : Fin (2 ^ n) ↦ 2 ^ k.1.popcount)
  have hw_eq : minRowWeight n I = 2 ^ j.1.popcount := by
    rw [minRowWeight_eq_inf' ⟨i, hi⟩, hj_eq]
  rw [hammingNorm_polarTransformRow] at hw_le_gi hgi_le
  rw [hw_eq] at hw_le_gi
  have hpop_le : j.1.popcount ≤ i.1.popcount :=
    (Nat.pow_le_pow_iff_right (by omega)).mp hw_le_gi
  have hpop_eq : i.1.popcount = j.1.popcount := by
    by_contra hne
    have hsucc : j.1.popcount + 1 ≤ i.1.popcount := by omega
    have hpow : 2 * 2 ^ j.1.popcount ≤ 2 ^ i.1.popcount := by
      calc
        2 * 2 ^ j.1.popcount = 2 ^ (j.1.popcount + 1) := by rw [pow_succ']
        _ ≤ 2 ^ i.1.popcount := Nat.pow_le_pow_right (by omega) hsucc
    rw [hw_eq] at hlt
    omega
  exact mem_minWeightIndices.mpr ⟨hi, by rw [hpop_eq, hw_eq]⟩

/-- For any nonzero message $m$ under `IsPreTransformMatrix I T`, if the encoded codeword
$c = u G_{2^n}$ ($u = \mathrm{ptpcPreTransform}\;\mathcal{I}\;T\;m$) has Hamming weight strictly
below $2 w_{\min}(\mathcal{I})$, then $\mathrm{supp}(u) \cap \mathcal{I}_{w_{\min}} \neq
\emptyset$. -/
theorem support_inter_minWeightIndices_nonempty_of_lt_two_mul {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}
    (hT : IsPreTransformMatrix I T) {m : I → ZMod 2} (hm : m ≠ 0)
    (hlt : hammingNorm (ptpcPreTransform I T m ᵥ* polarTransformMatrix n) <
      2 * minRowWeight n I) :
    ((Finset.univ.filter fun k ↦ ptpcPreTransform I T m k ≠ 0) ∩
      minWeightIndices n I).Nonempty := by
  have hS : (msgSupport I m).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt msgSupport_eq_empty_iff.mp hm)
  let i := (msgSupport I m).min' hS
  have hiS : i ∈ msgSupport I m := Finset.min'_mem _ hS
  have hiI : i ∈ I := (Finset.mem_filter.mp hiS).1
  have hci : ptpcPreTransform I T m ᵥ* polarTransformMatrix n ∈ ptpcCoset n I T i :=
    encode_mem_ptpcCoset_min hS
  have hi_min : i ∈ minWeightIndices n I :=
    (mem_minWeightIndices_of_mem_ptpcCoset_lt_two_mul hT hiI hci hlt).1
  have hui : ptpcPreTransform I T m i = 1 :=
    (ptpcPreTransform_min_active hT hiS (fun k hk ↦ Finset.min'_le _ k hk)).1
  refine ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hi_min⟩⟩
  rw [hui]
  exact one_ne_zero

/-! ### Section III-A.5: Counterexample for the Literal Unguarded Frozen Set -/

/-- Literal unguarded frozen complement $\mathcal{F} \setminus \mathcal{F}_i^*$ omitting the
subsequent-index restriction $f > i$. -/
def literalWeightNonIncreasingFrozen (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    Finset (Fin (2 ^ n)) :=
  frozenSet I \ weightIncreasingFrozen n I i

/-- Definitional expansion of `literalWeightNonIncreasingFrozen`. -/
theorem literalWeightNonIncreasingFrozen_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) :
    literalWeightNonIncreasingFrozen n I i = frozenSet I \ weightIncreasingFrozen n I i := (rfl)

/-- Membership in `literalWeightNonIncreasingFrozen`. -/
@[simp, grind =] theorem mem_literalWeightNonIncreasingFrozen {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {i f : Fin (2 ^ n)} :
    f ∈ literalWeightNonIncreasingFrozen n I i ↔
      f ∈ frozenSet I ∧ f ∉ weightIncreasingFrozen n I i :=
  Finset.mem_sdiff

/-- Genuine $(16, 2)$ counterexample $\mathcal{I} = \{3, 13\} \subseteq \mathrm{Fin}(2^4)$ showing
that $i = 3 \in \mathcal{I}_{w_{\min}}^*$, $0 \in \mathcal{F} \setminus \mathcal{F}_3^*$ with
$0 < 3$, and merging $(3, 0)$ violates both `ValidRowMerges` and upper-triangularity of $T$. -/
theorem erratum1_literalWeightNonIncreasingFrozen_counterexample :
    (3 : Fin (2 ^ 4)) ∈ preTransformableIndices 4 ({3, 13} : Finset (Fin (2 ^ 4))) ∧
      (0 : Fin (2 ^ 4)) ∈ literalWeightNonIncreasingFrozen 4 ({3, 13} : Finset (Fin (2 ^ 4))) 3 ∧
      ((0 : Fin (2 ^ 4)) < 3) ∧
      ¬ ValidRowMerges ({3, 13} : Finset (Fin (2 ^ 4))) {(3, 0)} ∧
      ¬ (rowMergeMatrix ({3, 13} : Finset (Fin (2 ^ 4))) {(3, 0)}).IsUpperTriangular := by
  have hmin : minRowWeight 4 ({3, 13} : Finset (Fin (2 ^ 4))) = 4 := by
    rw [minRowWeight_eq_inf' (by decide)]
    simp only [Nat.popcount_eq_length_bitIndices]
    decide
  refine ⟨?_, ?_, by decide, ?_, ?_⟩
  · rw [mem_preTransformableIndices, hmin]
    refine ⟨?_, ⟨(12 : Fin (2 ^ 4)), ?_⟩⟩
    · simp only [Nat.popcount_eq_length_bitIndices]
      decide
    · rw [mem_weightIncreasingFrozen_iff_xor_and]
      simp only [Nat.popcount_eq_length_bitIndices]
      decide
  · rw [mem_literalWeightNonIncreasingFrozen, mem_frozenSet,
      mem_weightIncreasingFrozen_iff_xor_and]
    simp only [Nat.popcount_eq_length_bitIndices]
    decide
  · rw [validRowMerges_iff]
    intro h
    have hp := h (3, 0) (Finset.mem_singleton_self _)
    exact absurd hp.2.2 (by decide)
  · intro htri
    have h0 : rowMergeMatrix ({3, 13} : Finset (Fin (2 ^ 4))) {(3, 0)} 3 0 = 0 :=
      htri (by decide : (0 : Fin (2 ^ 4)) < 3)
    rw [rowMergeMatrix_apply] at h0
    exact absurd h0 (by decide)

/-! ### Section III-A.6: Non-Pre-Transformable Cosets and Theorem 1 -/

/-- Adding any weight-non-increasing subsequent frozen row $f \in \mathcal{F}_i^\circ$ leaves the
Hamming weight of $g_i$ unchanged. -/
theorem hammingNorm_polarTransformRow_add_eq_of_mem_weightNonIncreasingFrozen {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {i f : Fin (2 ^ n)}
    (hf : f ∈ weightNonIncreasingFrozen n I i) :
    hammingNorm (polarTransformRow n i + polarTransformRow n f) =
      hammingNorm (polarTransformRow n i) := by
  rw [mem_weightNonIncreasingFrozen] at hf
  rw [hammingNorm_polarTransformRow]
  apply le_antisymm hf.2.2
  have hge := hammingNorm_polarTransformRow_add_sum_ge (H := {f})
    (i := i) (fun h hh ↦ by rw [Finset.mem_singleton.mp hh]; exact hf.2.1)
  simpa using hge

/-- For any non-pre-transformable minimum-weight coset index $i \in \mathcal{I}_{w_{\min}}^\circ$
and subsequent frozen index $f \in \mathcal{F}$ with $i < f$, adding $g_f$ to $g_i$ leaves the
Hamming weight equal to $w_{\min}(\mathcal{I})$. -/
theorem hammingNorm_polarTransformRow_add_eq_minRowWeight_of_mem_nonPreTransformableIndices
    {n : ℕ} {I : Finset (Fin (2 ^ n))} {i f : Fin (2 ^ n)}
    (hi : i ∈ nonPreTransformableIndices n I) (hf : f ∈ frozenSet I) (hif : i < f) :
    hammingNorm (polarTransformRow n i + polarTransformRow n f) = minRowWeight n I := by
  rw [mem_nonPreTransformableIndices] at hi
  rw [mem_frozenSet] at hf
  have hnot_inc : f ∉ weightIncreasingFrozen n I i := by rw [hi.2]; exact Finset.notMem_empty f
  have hnoninc : f ∈ weightNonIncreasingFrozen n I i := by
    rw [weightNonIncreasingFrozen_def, Finset.mem_sdiff, Finset.mem_filter, mem_frozenSet]
    exact ⟨⟨hf, hif⟩, hnot_inc⟩
  rw [hammingNorm_polarTransformRow_add_eq_of_mem_weightNonIncreasingFrozen hnoninc,
    hammingNorm_polarTransformRow, hi.1.2]

private theorem popcount_le_of_fin_two_pow {n : ℕ} (i : Fin (2 ^ n)) : i.1.popcount ≤ n := by
  rw [popcount_eq_sum_testBit_range i]
  calc
    ∑ l ∈ Finset.range n, (if i.1.testBit l then 1 else 0)
      ≤ ∑ _l ∈ Finset.range n, 1 := Finset.sum_le_sum fun l _ ↦ by split_ifs <;> omega
    _ = n := by simp

/-- On a nonempty decreasing polar rate-profile $\mathcal{I}$, the maximum element
$i^\circ = \max(\mathcal{I}_{w_{\min}})$ equals $2^n - 2^n / w_{\min}(\mathcal{I})$ and dominates
every $i \in \mathcal{I}_{w_{\min}}$ in the polar channel partial order. -/
theorem max_minWeightIndices_val_eq {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (hdec : IsDecreasingPolarSet n I) (hI : I.Nonempty) :
    let i₀ := (minWeightIndices n I).max' (minWeightIndices_nonempty hI)
    i₀.1 = 2 ^ n - 2 ^ n / minRowWeight n I ∧
      ∀ i ∈ minWeightIndices n I, PolarChannelLE n i i₀ := by
  intro i₀
  have hdec' := isDecreasingPolarSet_def n I ▸ hdec
  have hi₀_mem : i₀ ∈ minWeightIndices n I :=
    Finset.max'_mem (minWeightIndices n I) (minWeightIndices_nonempty hI)
  obtain ⟨hi₀I, hi₀_wt⟩ := mem_minWeightIndices.mp hi₀_mem
  let m := i₀.1.popcount
  have hm : m ≤ n := popcount_le_of_fin_two_pow i₀
  let k₀ : Fin (2 ^ n) :=
    ⟨2 ^ n - 2 ^ (n - m), Nat.sub_lt (Nat.two_pow_pos n) (Nat.two_pow_pos _)⟩
  have hi₀_k₀ : PolarChannelLE n i₀ k₀ :=
    polarChannelLE_two_pow_sub_two_pow_of_popcount_eq hm rfl
  have hk₀I : k₀ ∈ I := hdec' hi₀I hi₀_k₀
  have hk₀_pop : k₀.1.popcount = m := popcount_two_pow_sub_two_pow hm
  have hk₀_mem : k₀ ∈ minWeightIndices n I :=
    mem_minWeightIndices.mpr ⟨hk₀I, by rw [hk₀_pop]; exact hi₀_wt⟩
  have hi₀_eq_k₀ : i₀ = k₀ :=
    le_antisymm (le_of_polarChannelLE hi₀_k₀) (Finset.le_max' _ k₀ hk₀_mem)
  refine ⟨?_, ?_⟩
  · rw [hi₀_eq_k₀, ← hi₀_wt, Nat.pow_div hm (by omega)]
  · intro i hi
    have hi_wt := (mem_minWeightIndices.mp hi).2
    have hpop : i.1.popcount = m :=
      Nat.pow_right_injective (by omega) (hi_wt.trans hi₀_wt.symm)
    rw [hi₀_eq_k₀]
    exact polarChannelLE_two_pow_sub_two_pow_of_popcount_eq hm hpop

/-- On a nonempty decreasing polar rate-profile $\mathcal{I}$, the tail interval
$\mathbb{Z}_{i^\circ:2^n}$ equals $\{j \mid i^\circ \preccurlyeq j\}$ and is contained in
$\mathcal{I}$. -/
theorem tail_subset_of_isDecreasingPolarSet {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (hdec : IsDecreasingPolarSet n I) (hI : I.Nonempty) :
    let i₀ := (minWeightIndices n I).max' (minWeightIndices_nonempty hI)
    finRangeInterval n i₀.1 (2 ^ n) = Finset.univ.filter (PolarChannelLE n i₀) ∧
      finRangeInterval n i₀.1 (2 ^ n) ⊆ I := by
  intro i₀
  have hdec' := isDecreasingPolarSet_def n I ▸ hdec
  have hi₀_mem : i₀ ∈ minWeightIndices n I :=
    Finset.max'_mem (minWeightIndices n I) (minWeightIndices_nonempty hI)
  obtain ⟨hi₀I, hi₀_wt⟩ := mem_minWeightIndices.mp hi₀_mem
  let m := i₀.1.popcount
  have hm : m ≤ n := popcount_le_of_fin_two_pow i₀
  have hval := (max_minWeightIndices_val_eq hdec hI).1
  change i₀.1 = 2 ^ n - 2 ^ n / minRowWeight n I at hval
  rw [← hi₀_wt, Nat.pow_div hm (by omega)] at hval
  have hi₀_eq : i₀ = ⟨2 ^ n - 2 ^ (n - m),
      Nat.sub_lt (Nat.two_pow_pos n) (Nat.two_pow_pos _)⟩ := Fin.ext hval
  have hfilter : finRangeInterval n i₀.1 (2 ^ n) = Finset.univ.filter (PolarChannelLE n i₀) := by
    ext j
    simp only [mem_finRangeInterval, j.2, and_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi₀_eq, polarChannelLE_of_two_pow_sub_two_pow_iff hm j]
  refine ⟨hfilter, ?_⟩
  rw [hfilter]
  intro j hj
  exact hdec' hi₀I (Finset.mem_filter.mp hj).2

/-- If the entire tail $\mathbb{Z}_{i_0:2^n}$ is contained in $\mathcal{I}$ and
`IsPreTransformMatrix I T` holds, then every polar row $g_j$ with $j \ge i_0$ belongs to
$\mathcal{P}(\mathcal{I}, T)$, and $g_{i_0} \in \mathcal{P}_{i_0}(\mathcal{I}, T)$. -/
theorem polarTransformRow_mem_ptpcCode_of_tail_subset {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)} (hT : IsPreTransformMatrix I T)
    {i₀ : Fin (2 ^ n)} (htail : finRangeInterval n i₀.1 (2 ^ n) ⊆ I) :
    (∀ j : Fin (2 ^ n), i₀ ≤ j → polarTransformRow n j ∈ ptpcCode n I T) ∧
      polarTransformRow n i₀ ∈ ptpcCoset n I T i₀ := by
  have hmemI : ∀ j : Fin (2 ^ n), i₀ ≤ j → j ∈ I := fun j hj ↦
    htail (mem_finRangeInterval.mpr ⟨hj, j.2⟩)
  have hrow_mem : ∀ d : ℕ, ∀ j : Fin (2 ^ n), 2 ^ n - 1 - j.1 = d → i₀ ≤ j →
      polarTransformRow n j ∈ ptpcCode n I T := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hjd hij
      have hjI : j ∈ I := hmemI j hij
      have hgen_mem : (T * polarTransformMatrix n).row j ∈ ptpcCode n I T := by
        rw [mem_ptpcCode_iff]
        refine ⟨subsetMsg I {j}, ?_⟩
        rw [encode_subsetMsg T (Finset.singleton_subset_iff.mpr hjI), Finset.sum_singleton]
      let U := Finset.univ.filter fun k ↦ j < k ∧ T j k = 1
      have hrow_exp : (T * polarTransformMatrix n).row j =
          polarTransformRow n j + ∑ k ∈ U, polarTransformRow n k := by
        rw [row_mul_polarTransformMatrix_eq_sum_support]
        have hsupp_eq : (Finset.univ.filter fun k ↦ T j k = 1) = insert j U := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, U]
          constructor
          · intro h1
            rcases lt_trichotomy k j with hlt | rfl | hgt
            · exact absurd ((hT.apply_eq_zero_of_lt hlt).symm.trans h1) zero_ne_one
            · exact Or.inl rfl
            · exact Or.inr ⟨hgt, h1⟩
          · rintro (rfl | ⟨_, h1⟩)
            · exact hT.diag_eq_one hjI
            · exact h1
        have hjU : j ∉ U := fun hmem ↦ lt_irrefl j (Finset.mem_filter.mp hmem).2.1
        rw [hsupp_eq, Finset.sum_insert hjU]
      have hpolar_eq : polarTransformRow n j =
          (T * polarTransformMatrix n).row j + ∑ k ∈ U, polarTransformRow n k := by
        ext col
        have hcol := congrFun hrow_exp col
        simp only [Pi.add_apply] at hcol ⊢
        rw [hcol, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hpolar_eq]
      refine (ptpcCode n I T).add_mem hgen_mem ((ptpcCode n I T).sum_mem fun k hk ↦ ?_)
      have hjk : j < k := (Finset.mem_filter.mp hk).2.1
      have hk2 := k.2
      exact ih (2 ^ n - 1 - k.1) (by omega) k rfl (hij.trans hjk.le)
  have hall : ∀ j : Fin (2 ^ n), i₀ ≤ j → polarTransformRow n j ∈ ptpcCode n I T :=
    fun j hj ↦ hrow_mem (2 ^ n - 1 - j.1) j rfl hj
  refine ⟨hall, ?_⟩
  obtain ⟨m, hm_enc⟩ := mem_ptpcCode_iff.mp (hall i₀ le_rfl)
  let e₀ : Fin (2 ^ n) → ZMod 2 := Pi.single i₀ 1
  have hsingle_enc : e₀ ᵥ* polarTransformMatrix n = polarTransformRow n i₀ := by
    ext col
    simp only [vecMul, dotProduct, polarTransformRow_apply, e₀]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hu_eq : ptpcPreTransform I T m = e₀ := by
    calc
      ptpcPreTransform I T m
        = (ptpcPreTransform I T m ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n :=
          (vecMul_polarTransformMatrix_vecMul n _).symm
      _ = (e₀ ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n := by
          rw [hm_enc, hsingle_enc]
      _ = e₀ := vecMul_polarTransformMatrix_vecMul n _
  have hm0 : m ≠ 0 := by
    intro hm0
    subst hm0
    have h1 : (0 : Fin (2 ^ n) → ZMod 2) i₀ = e₀ i₀ := by
      simpa [ptpcPreTransform_def] using congrFun hu_eq i₀
    simp [e₀] at h1
  have hS : (msgSupport I m).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt msgSupport_eq_empty_iff.mp hm0)
  let r := (msgSupport I m).min' hS
  have hr_mem : r ∈ msgSupport I m := Finset.min'_mem _ hS
  have hur : ptpcPreTransform I T m r = 1 :=
    (ptpcPreTransform_min_active hT hr_mem (fun k hk ↦ Finset.min'_le _ k hk)).1
  have hr_eq : r = i₀ := by
    rw [hu_eq] at hur
    by_contra hne
    simp only [e₀, Pi.single_eq_of_ne hne] at hur
    exact zero_ne_one hur
  have hcoset := encode_mem_ptpcCoset_min (T := T) hS
  change ptpcPreTransform I T m ᵥ* polarTransformMatrix n ∈ ptpcCoset n I T r at hcoset
  rwa [hm_enc, hr_eq] at hcoset

/-- On a nonempty decreasing polar rate-profile $\mathcal{I}$, the largest minimum-weight index
$i^\circ = \max(\mathcal{I}_{w_{\min}})$ belongs to $\mathcal{I}_{w_{\min}}^\circ$, so
$\mathcal{I}_{w_{\min}}^\circ \neq \emptyset$. -/
theorem max_minWeightIndices_mem_nonPreTransformableIndices {n : ℕ}
    {I : Finset (Fin (2 ^ n))} (hdec : IsDecreasingPolarSet n I) (hI : I.Nonempty) :
    (minWeightIndices n I).max' (minWeightIndices_nonempty hI) ∈
      nonPreTransformableIndices n I := by
  let i₀ := (minWeightIndices n I).max' (minWeightIndices_nonempty hI)
  have hi₀_min : i₀ ∈ minWeightIndices n I :=
    Finset.max'_mem (minWeightIndices n I) (minWeightIndices_nonempty hI)
  have htail := (tail_subset_of_isDecreasingPolarSet hdec hI).2
  rw [mem_nonPreTransformableIndices_iff]
  refine ⟨hi₀_min, Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_⟩
  rw [mem_weightIncreasingFrozen] at hf
  exact hf.1 (htail (mem_finRangeInterval.mpr ⟨hf.2.1.le, f.2⟩))

/-- Every nonempty decreasing polar rate-profile $\mathcal{I}$ has at least one
non-pre-transformable minimum-weight coset ($\mathcal{I}_{w_{\min}}^\circ \neq \emptyset$). -/
theorem nonPreTransformableIndices_nonempty_of_isDecreasingPolarSet {n : ℕ}
    {I : Finset (Fin (2 ^ n))} (hdec : IsDecreasingPolarSet n I) (hI : I.Nonempty) :
    (nonPreTransformableIndices n I).Nonempty :=
  ⟨_, max_minWeightIndices_mem_nonPreTransformableIndices hdec hI⟩

/-- Minimum-distance invariance on decreasing polar rate-profiles: every pre-transformed polar code
$\mathcal{P}(\mathcal{I}, T)$ with decreasing rate-profile $\mathcal{I}$ has the same minimum
Hamming distance as the plain polar code $\mathcal{P}(\mathcal{I})$. -/
theorem hammingMinDist_ptpcCode_eq_of_isDecreasingPolarSet {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}
    (hdec : IsDecreasingPolarSet n I) (hT : IsPreTransformMatrix I T) :
    Set.hammingMinDist (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)) =
      Set.hammingMinDist (polarCode n I : Set (Fin (2 ^ n) → ZMod 2)) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [ptpcCode_empty, polarCode_empty]
  · apply le_antisymm
    · let i₀ := (minWeightIndices n I).max' (minWeightIndices_nonempty hI)
      have hi₀_min : i₀ ∈ minWeightIndices n I :=
        Finset.max'_mem (minWeightIndices n I) (minWeightIndices_nonempty hI)
      have hwt : hammingNorm (polarTransformRow n i₀) = minRowWeight n I :=
        (mem_minWeightIndices_iff_hammingNorm.mp hi₀_min).2
      have htail := (tail_subset_of_isDecreasingPolarSet hdec hI).2
      have hmem : polarTransformRow n i₀ ∈ ptpcCode n I T :=
        (polarTransformRow_mem_ptpcCode_of_tail_subset hT htail).1 i₀ le_rfl
      have hne0 : polarTransformRow n i₀ ≠ 0 := by
        intro h0
        have hw_pos := minRowWeight_pos hI
        rw [← hwt, h0, hammingNorm_zero] at hw_pos
        exact lt_irrefl 0 hw_pos
      calc
        Set.hammingMinDist (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2))
          ≤ hammingNorm (polarTransformRow n i₀) :=
            Set.hammingMinDist_le_hammingNorm (ptpcCode n I T).zero_mem hmem hne0
        _ = Set.hammingMinDist (polarCode n I : Set (Fin (2 ^ n) → ZMod 2)) := by
            rw [hwt, minRowWeight_def]
    · rw [← minRowWeight_def]
      exact minRowWeight_le_hammingMinDist_ptpcCode hT

/-- Equivalent formulation of minimum-distance invariance in terms of `minRowWeight`. -/
theorem hammingMinDist_ptpcCode_eq_minRowWeight_of_isDecreasingPolarSet {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}
    (hdec : IsDecreasingPolarSet n I) (hT : IsPreTransformMatrix I T) :
    Set.hammingMinDist (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)) = minRowWeight n I := by
  rw [hammingMinDist_ptpcCode_eq_of_isDecreasingPolarSet hdec hT, minRowWeight_def]

/-- Valid row-merge pre-transformations preserve minimum distance on decreasing polar
rate-profiles. -/
theorem hammingMinDist_rowMergedPolarCode_eq_of_isDecreasingPolarSet {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hdec : IsDecreasingPolarSet n I) (hR : ValidRowMerges I R) :
    Set.hammingMinDist (rowMergedPolarCode n I R : Set (Fin (2 ^ n) → ZMod 2)) =
      Set.hammingMinDist (polarCode n I : Set (Fin (2 ^ n) → ZMod 2)) := by
  rw [rowMergedPolarCode_def]
  exact hammingMinDist_ptpcCode_eq_of_isDecreasingPolarSet hdec
    (isPreTransformMatrix_rowMergeMatrix hR)

/-! ### Section III-C.1 & Section V: Verified Examples 1–2 and Row-Merge Designs -/

private def suffixWeightVal (n a t : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦ decide (t ≤ k) && a.testBit k).length

private theorem polarSuffixWeight_eq_suffixWeightVal {n : ℕ} (i : Fin (2 ^ n)) (t : ℕ) :
    polarSuffixWeight n i t = suffixWeightVal n i.1 t := by
  rw [polarSuffixWeight_def, suffixWeightVal]
  let L := (List.range n).filter fun k ↦ decide (t ≤ k) && i.1.testBit k
  have hnodup : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hfin : L.toFinset = (Finset.Ico t n).filter (fun k ↦ i.1.testBit k = true) := by
    ext k
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ico]
    tauto
  change _ = L.length
  rw [← List.toFinset_card_of_nodup hnodup, hfin]

private def channelLEBool (n a b : ℕ) : Bool :=
  (List.range n).all fun t ↦ decide (suffixWeightVal n a t ≤ suffixWeightVal n b t)

private theorem polarChannelLE_iff_channelLEBool {n : ℕ} {i j : Fin (2 ^ n)} :
    PolarChannelLE n i j ↔ channelLEBool n i.1 j.1 = true := by
  rw [polarChannelLE_iff_polarSuffixWeight_le]
  simp only [channelLEBool, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    polarSuffixWeight_eq_suffixWeightVal]

private theorem polarMinimalGenerators_polarUpperClosure_of_antichain {n : ℕ}
    {S : Finset (Fin (2 ^ n))}
    (hanti : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → channelLEBool n k.1 i.1 = false) :
    polarMinimalGenerators n (polarUpperClosure n S) = S := by
  ext i
  rw [mem_polarMinimalGenerators]
  constructor
  · rintro ⟨hi_cl, hmin⟩
    obtain ⟨s, hs, hsi⟩ := mem_polarUpperClosure.mp hi_cl
    have h_eq := hmin s (subset_polarUpperClosure n S hs) hsi
    exact h_eq ▸ hs
  · intro hiS
    refine ⟨subset_polarUpperClosure n S hiS, fun k hk_cl hki ↦ ?_⟩
    obtain ⟨s, hsS, hsk⟩ := mem_polarUpperClosure.mp hk_cl
    have hsi : PolarChannelLE n s i := polarChannelLE_trans hsk hki
    have hsi_eq : i = s := by
      by_contra hne
      have hbool := polarChannelLE_iff_channelLEBool.mp hsi
      rw [hanti i hiS s hsS hne] at hbool
      exact Bool.false_ne_true hbool
    subst hsi_eq
    exact polarChannelLE_antisymm hki hsk

private theorem hammingMinDist_polarCode_polarUpperClosure_eq_inf' {n : ℕ}
    {S : Finset (Fin (2 ^ n))} (hS : S.Nonempty) :
    Set.hammingMinDist (polarCode n (polarUpperClosure n S) : Set (Fin (2 ^ n) → ZMod 2)) =
      S.inf' hS (fun s ↦ 2 ^ s.1.popcount) := by
  have hcl_ne : (polarUpperClosure n S).Nonempty := hS.mono (subset_polarUpperClosure n S)
  rw [hammingMinDist_polarCode_eq_inf' hcl_ne]
  apply le_antisymm
  · refine Finset.le_inf' hS _ fun s hs ↦ ?_
    exact Finset.inf'_le _ (subset_polarUpperClosure n S hs)
  · refine Finset.le_inf' hcl_ne _ fun j hj ↦ ?_
    obtain ⟨s, hs, hsj⟩ := mem_polarUpperClosure.mp hj
    exact (Finset.inf'_le _ hs).trans
      (Nat.pow_le_pow_right (by omega) (popcount_le_of_polarChannelLE hsj))

private theorem card_finset_eq_countP_range {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (P : ℕ → Bool) (hI : ∀ j : Fin (2 ^ n), j ∈ I ↔ P j.1 = true) :
    I.card = (List.range (2 ^ n)).countP P := by
  have hnodup : ((List.range (2 ^ n)).filter P).Nodup := List.Nodup.filter _ List.nodup_range
  have hbij : I = (((List.range (2 ^ n)).filter P).toFinset.attach.image
      fun k ↦ (⟨k.1, List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp k.2)).1⟩ : Fin (2 ^ n))) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      List.mem_toFinset, List.mem_filter, List.mem_range, hI]
    constructor
    · intro hj; exact ⟨j.1, ⟨j.2, hj⟩, Fin.ext rfl⟩
    · rintro ⟨k, ⟨_, hpk⟩, rfl⟩; exact hpk
  rw [hbij, Finset.card_image_of_injective, Finset.card_attach,
    List.toFinset_card_of_nodup hnodup, List.countP_eq_length_filter]
  intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

private theorem list_injOn_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {L : List α}, (L.map f).Nodup → ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q
  | [], _, p, hp, _, _, _ => nomatch hp
  | a :: l, hnd, p, hp, q, hq, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpl <;> rcases List.mem_cons.mp hq with rfl | hql
    · rfl
    · exact (hnd.1 (heq ▸ List.mem_map_of_mem hql)).elim
    · exact (hnd.1 (heq.symm ▸ List.mem_map_of_mem hpl)).elim
    · exact list_injOn_of_nodup_map hnd.2 p hpl q hql heq

private theorem disjointFrozenTargets_of_toFinset {n : ℕ}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    {L : List (Fin (2 ^ n) × Fin (2 ^ n))}
    (hRL : R = L.toFinset) (hsnd : (L.map Prod.snd).Nodup) :
    DisjointFrozenTargets R := by
  rw [disjointFrozenTargets_iff, hRL]
  intro p hp q hq heq
  rw [List.mem_toFinset] at hp hq
  exact congrArg Prod.fst (list_injOn_of_nodup_map hsnd p hp q hq heq)

/-- The Reed–Muller code $\mathcal{RM}(3, 7)$ of block length $128$ has dimension $64$ and minimum
Hamming distance $16$. -/
theorem rm_three_seven_params :
    Module.finrank (ZMod 2) (polarCode 7 (polarReedMullerSet 3 7)) = 64 ∧
      Set.hammingMinDist
        (polarCode 7 (polarReedMullerSet 3 7) : Set (Fin (2 ^ 7) → ZMod 2)) = 16 := by
  rw [finrank_polarCode_polarReedMullerSet, hammingMinDist_polarCode_polarReedMullerSet]
  decide

/-- Decreasing rate-profile $\mathcal{I}$ of the $(128, 60)$ polar code generated by minimal
information set $\mathcal{I}_{\min} = \{29, 43, 71\}$. -/
def example1Profile : Finset (Fin (2 ^ 7)) :=
  polarUpperClosure 7 ({29, 43, 71} : Finset (Fin (2 ^ 7)))

/-- Definitional expansion of `example1Profile`. -/
theorem example1Profile_def :
    example1Profile = polarUpperClosure 7 ({29, 43, 71} : Finset (Fin (2 ^ 7))) := (rfl)

private theorem mem_example1Profile_iff_bool (j : Fin (2 ^ 7)) :
    j ∈ example1Profile ↔ ([29, 43, 71].any fun s ↦ channelLEBool 7 s j.1) = true := by
  rw [example1Profile_def, mem_polarUpperClosure]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    polarChannelLE_iff_channelLEBool, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.or_false]
  rfl

/-- `example1Profile` is a decreasing polar rate-profile. -/
theorem isDecreasingPolarSet_example1Profile : IsDecreasingPolarSet 7 example1Profile :=
  isDecreasingPolarSet_polarUpperClosure 7 _

/-- `example1Profile` has dimension $K = 60$. -/
theorem card_example1Profile : example1Profile.card = 60 := by
  rw [card_finset_eq_countP_range
    (fun x ↦ [29, 43, 71].any fun s ↦ channelLEBool 7 s x) mem_example1Profile_iff_bool]
  decide +kernel

/-- The minimal information set of `example1Profile` is $\{29, 43, 71\}$. -/
theorem polarMinimalGenerators_example1Profile :
    polarMinimalGenerators 7 example1Profile = ({29, 43, 71} : Finset (Fin (2 ^ 7))) := by
  apply polarMinimalGenerators_polarUpperClosure_of_antichain
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  decide

/-- The plain $(128, 60)$ polar code on `example1Profile` has minimum Hamming distance $16$. -/
theorem hammingMinDist_polarCode_example1Profile :
    Set.hammingMinDist (polarCode 7 example1Profile : Set (Fin (2 ^ 7) → ZMod 2)) = 16 := by
  rw [example1Profile_def,
    hammingMinDist_polarCode_polarUpperClosure_eq_inf' (Finset.insert_nonempty _ _)]
  apply le_antisymm
  · refine (Finset.inf'_le _ (b := (29 : Fin (2 ^ 7))) (Finset.mem_insert_self _ _)).trans ?_
    simp only [Nat.popcount_eq_length_bitIndices]
    decide
  · refine Finset.le_inf' _ _ ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Nat.popcount_eq_length_bitIndices]
    decide

/-- The $17$ row-merge pairs $\mathcal{R}$ for the $(128, 60)$ design on `example1Profile`. -/
def example1RowMerges : Finset (Fin (2 ^ 7) × Fin (2 ^ 7)) :=
  {(29, 34), (30, 35), (43, 70), (45, 50), (46, 73), (51, 68),
   (53, 74), (54, 69), (57, 66), (58, 67), (60, 65), (75, 100),
   (78, 81), (83, 104), (85, 98), (86, 112), (92, 97)}

private def example1RowMergeList : List (Fin (2 ^ 7) × Fin (2 ^ 7)) :=
  [(29, 34), (30, 35), (43, 70), (45, 50), (46, 73), (51, 68),
   (53, 74), (54, 69), (57, 66), (58, 67), (60, 65), (75, 100),
   (78, 81), (83, 104), (85, 98), (86, 112), (92, 97)]

private theorem example1RowMerges_eq_toFinset :
    example1RowMerges = example1RowMergeList.toFinset := by
  apply Finset.Subset.antisymm <;> simp [example1RowMerges, example1RowMergeList]

/-- All $17$ pairs in `example1RowMerges` are valid row-merges for `example1Profile`. -/
theorem validRowMerges_example1 : ValidRowMerges example1Profile example1RowMerges := by
  rw [validRowMerges_iff]
  simp only [example1RowMerges, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    mem_example1Profile_iff_bool]
  decide

/-- The frozen targets of `example1RowMerges` are pairwise distinct. -/
theorem disjointFrozenTargets_example1 : DisjointFrozenTargets example1RowMerges :=
  disjointFrozenTargets_of_toFinset example1RowMerges_eq_toFinset (by decide)

/-- Verified parameters of the $(128, 60)$ row-merged polar code: $|\mathcal{D}| = 17$,
$N_{\mathrm{XOR}} = 0$, dimension $60$, and minimum Hamming distance $16$. -/
theorem example1_rowMergedPolarCode_params :
    (dynamicFrozenSet example1Profile
        (rowMergeMatrix example1Profile example1RowMerges)).card = 17 ∧
      totalDynamicFrozenXorCount example1Profile
        (rowMergeMatrix example1Profile example1RowMerges) = 0 ∧
      Module.finrank (ZMod 2)
        (rowMergedPolarCode 7 example1Profile example1RowMerges) = 60 ∧
      Set.hammingMinDist
        (rowMergedPolarCode 7 example1Profile example1RowMerges :
          Set (Fin (2 ^ 7) → ZMod 2)) = 16 := by
  refine ⟨?_, totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero disjointFrozenTargets_example1,
    ?_, ?_⟩
  · rw [card_dynamicFrozenSet_rowMergeMatrix validRowMerges_example1
      disjointFrozenTargets_example1, example1RowMerges_eq_toFinset,
      List.toFinset_card_of_nodup (by decide)]
    rfl
  · rw [finrank_rowMergedPolarCode validRowMerges_example1, card_example1Profile]
  · rw [hammingMinDist_rowMergedPolarCode_eq_of_isDecreasingPolarSet
      isDecreasingPolarSet_example1Profile validRowMerges_example1,
      hammingMinDist_polarCode_example1Profile]

/-- The Reed–Muller code $\mathcal{RM}(3, 8)$ of block length $256$ has dimension $93$ and minimum
Hamming distance $32$. -/
theorem rm_three_eight_params :
    Module.finrank (ZMod 2) (polarCode 8 (polarReedMullerSet 3 8)) = 93 ∧
      Set.hammingMinDist
        (polarCode 8 (polarReedMullerSet 3 8) : Set (Fin (2 ^ 8) → ZMod 2)) = 32 := by
  rw [finrank_polarCode_polarReedMullerSet, hammingMinDist_polarCode_polarReedMullerSet]
  decide

/-- Decreasing rate-profile $\mathcal{I}$ of the $(256, 75)$ polar code generated by minimal
information set $\mathcal{I}_{\min} = \{63, 115, 157, 167\}$. -/
def example2Profile : Finset (Fin (2 ^ 8)) :=
  polarUpperClosure 8 ({63, 115, 157, 167} : Finset (Fin (2 ^ 8)))

/-- Definitional expansion of `example2Profile`. -/
theorem example2Profile_def :
    example2Profile = polarUpperClosure 8 ({63, 115, 157, 167} : Finset (Fin (2 ^ 8))) := (rfl)

private theorem mem_example2Profile_iff_bool (j : Fin (2 ^ 8)) :
    j ∈ example2Profile ↔
      ([63, 115, 157, 167].any fun s ↦ channelLEBool 8 s j.1) = true := by
  rw [example2Profile_def, mem_polarUpperClosure]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    polarChannelLE_iff_channelLEBool, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.or_false]
  rfl

/-- `example2Profile` is a decreasing polar rate-profile. -/
theorem isDecreasingPolarSet_example2Profile : IsDecreasingPolarSet 8 example2Profile :=
  isDecreasingPolarSet_polarUpperClosure 8 _

/-- `example2Profile` has dimension $K = 75$. -/
theorem card_example2Profile : example2Profile.card = 75 := by
  rw [card_finset_eq_countP_range
    (fun x ↦ [63, 115, 157, 167].any fun s ↦ channelLEBool 8 s x) mem_example2Profile_iff_bool]
  decide +kernel

/-- The minimal information set of `example2Profile` is $\{63, 115, 157, 167\}$. -/
theorem polarMinimalGenerators_example2Profile :
    polarMinimalGenerators 8 example2Profile =
      ({63, 115, 157, 167} : Finset (Fin (2 ^ 8))) := by
  apply polarMinimalGenerators_polarUpperClosure_of_antichain
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  decide

/-- The plain $(256, 75)$ polar code on `example2Profile` has minimum Hamming distance $32$. -/
theorem hammingMinDist_polarCode_example2Profile :
    Set.hammingMinDist (polarCode 8 example2Profile : Set (Fin (2 ^ 8) → ZMod 2)) = 32 := by
  rw [example2Profile_def,
    hammingMinDist_polarCode_polarUpperClosure_eq_inf' (Finset.insert_nonempty _ _)]
  apply le_antisymm
  · refine (Finset.inf'_le _ (b := (115 : Fin (2 ^ 8)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans ?_
    simp only [Nat.popcount_eq_length_bitIndices]
    decide
  · refine Finset.le_inf' _ _ ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Nat.popcount_eq_length_bitIndices]
    decide

/-- The $24$ row-merge pairs $\mathcal{R}$ for the $(256, 75)$ design on `example2Profile`. -/
def example2RowMerges : Finset (Fin (2 ^ 8) × Fin (2 ^ 8)) :=
  {(115, 133), (117, 134), (118, 129), (121, 131), (122, 135),
   (124, 130), (157, 162), (158, 163), (167, 201), (171, 198),
   (173, 178), (174, 208), (179, 197), (181, 194), (182, 202),
   (185, 204), (186, 195), (188, 193), (199, 232), (206, 209),
   (211, 240), (213, 226), (217, 228), (218, 225)}

private def example2RowMergeList : List (Fin (2 ^ 8) × Fin (2 ^ 8)) :=
  [(115, 133), (117, 134), (118, 129), (121, 131), (122, 135),
   (124, 130), (157, 162), (158, 163), (167, 201), (171, 198),
   (173, 178), (174, 208), (179, 197), (181, 194), (182, 202),
   (185, 204), (186, 195), (188, 193), (199, 232), (206, 209),
   (211, 240), (213, 226), (217, 228), (218, 225)]

private theorem example2RowMerges_eq_toFinset :
    example2RowMerges = example2RowMergeList.toFinset := by
  apply Finset.Subset.antisymm <;> simp [example2RowMerges, example2RowMergeList]

/-- All $24$ pairs in `example2RowMerges` are valid row-merges for `example2Profile`. -/
theorem validRowMerges_example2 : ValidRowMerges example2Profile example2RowMerges := by
  rw [validRowMerges_iff, example2RowMerges_eq_toFinset]
  suffices (example2RowMergeList.all fun p ↦
      ([63, 115, 157, 167].any fun s ↦ channelLEBool 8 s p.1.1) &&
        !([63, 115, 157, 167].any fun s ↦ channelLEBool 8 s p.2.1) &&
        decide (p.1 < p.2)) = true by
    intro p hp
    rw [List.mem_toFinset] at hp
    have h := List.all_eq_true.mp this p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨(mem_example2Profile_iff_bool p.1).mpr h.1.1,
      fun hm ↦ Bool.false_ne_true (h.1.2.symm.trans ((mem_example2Profile_iff_bool p.2).mp hm)),
      h.2⟩
  decide

/-- The frozen targets of `example2RowMerges` are pairwise distinct. -/
theorem disjointFrozenTargets_example2 : DisjointFrozenTargets example2RowMerges :=
  disjointFrozenTargets_of_toFinset example2RowMerges_eq_toFinset (by decide)

/-- Verified parameters of the $(256, 75)$ row-merged polar code: $|\mathcal{D}| = 24$,
$N_{\mathrm{XOR}} = 0$, dimension $75$, and minimum Hamming distance $32$. -/
theorem example2_rowMergedPolarCode_params :
    (dynamicFrozenSet example2Profile
        (rowMergeMatrix example2Profile example2RowMerges)).card = 24 ∧
      totalDynamicFrozenXorCount example2Profile
        (rowMergeMatrix example2Profile example2RowMerges) = 0 ∧
      Module.finrank (ZMod 2)
        (rowMergedPolarCode 8 example2Profile example2RowMerges) = 75 ∧
      Set.hammingMinDist
        (rowMergedPolarCode 8 example2Profile example2RowMerges :
          Set (Fin (2 ^ 8) → ZMod 2)) = 32 := by
  refine ⟨?_, totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero disjointFrozenTargets_example2,
    ?_, ?_⟩
  · rw [card_dynamicFrozenSet_rowMergeMatrix validRowMerges_example2
      disjointFrozenTargets_example2, example2RowMerges_eq_toFinset,
      List.toFinset_card_of_nodup (by decide)]
    rfl
  · rw [finrank_rowMergedPolarCode validRowMerges_example2, card_example2Profile]
  · rw [hammingMinDist_rowMergedPolarCode_eq_of_isDecreasingPolarSet
      isDecreasingPolarSet_example2Profile validRowMerges_example2,
      hammingMinDist_polarCode_example2Profile]

end Papers.arxiv_2312_14749
