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

public import PaperLib.InformationTheory.Coding.PolarCode.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Tactic.FinCases

/-!
# Pre-Transformed Polar Codes, Row-Merge Pre-Transforms, and Rate-Profile Index Sets

This module formalizes the foundational algebraic definitions and identities from Section II-A,
Section II-B (minimum distance and weight distribution), Section II-D (pre-transformed polar
codes, Eqs. `eq:precoder` and `eq:dynamicFrozenBit`, Footnote 1 universal systematic PTPC
representation, CRC-aided polar codes, PAC codes, row-merged polar codes, and dynamic-frozen XOR
complexity), and the shared Section III-A rate-profile index sets of `arXiv:2312.14749v1`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14749.finRangeInterval`,
  `Papers.arxiv_2312_14749.finInitialInterval`,
  `Papers.arxiv_2312_14749.val_eq_sum_testBit_two_pow`,
  `Papers.arxiv_2312_14749.popcount_eq_sum_testBit_range`:
  integer interval finsets $\mathbb{Z}_{a:b}$, $\mathbb{Z}_b$ and binary expansion / weight laws.
* `Papers.arxiv_2312_14749.IsPreTransformMatrix`,
  `Papers.arxiv_2312_14749.IsSystematicPreTransform`,
  `Papers.arxiv_2312_14749.ptpcPreTransform`, `Papers.arxiv_2312_14749.ptpcCode`,
  `Papers.arxiv_2312_14749.exists_ptpcCode_eq_of_linearCode`:
  pre-transformed polar codes $\mathcal{P}(\mathcal{I}, T)$, Eqs. `eq:precoder` and
  `eq:dynamicFrozenBit`, dimension and minimum-distance characterizations, and Footnote 1
  universal systematic PTPC representation.
* `Papers.arxiv_2312_14749.IsCrcAidedPreTransform`,
  `Papers.arxiv_2312_14749.pacPreTransformMatrix`,
  `Papers.arxiv_2312_14749.ValidRowMerges`, `Papers.arxiv_2312_14749.DisjointFrozenTargets`,
  `Papers.arxiv_2312_14749.rowMergeMatrix`, `Papers.arxiv_2312_14749.rowMergedPolarCode`,
  `Papers.arxiv_2312_14749.dynamicFrozenXorCount`,
  `Papers.arxiv_2312_14749.totalDynamicFrozenXorCount`:
  CRC-aided, PAC, and row-merged PTPC specializations, repetition laws, and zero XOR precoding
  overhead.
* `Papers.arxiv_2312_14749.minRowWeight`, `Papers.arxiv_2312_14749.minWeightIndices`,
  `Papers.arxiv_2312_14749.weightIncreasingFrozen`,
  `Papers.arxiv_2312_14749.weightNonIncreasingFrozen`,
  `Papers.arxiv_2312_14749.preTransformableIndices`,
  `Papers.arxiv_2312_14749.nonPreTransformableIndices`:
  Section III-A rate-profile index partitions $\mathcal{I}_{w_{\min}}$, $\mathcal{F}_i^*$,
  $\mathcal{F}_i^\circ$, $\mathcal{I}_{w_{\min}}^*$, and $\mathcal{I}_{w_{\min}}^\circ$.

## Source correspondence

* `sec_preliminaries.tex`: lines 3–21, 31–38, 64–106
  (Eqs. `eq:polarEncoding`, `eq:precoder`, `eq:dynamicFrozenBit`, Footnote 1, Subsec. `rowmerged`)
* `sec_design.tex`: lines 27–56
* `sec_results.tex`: lines 153–167 (Table `tab:precoding checks`)

## Formalization Notes

* `sec_design.tex:41`: writes $\mathcal{F}_i^\circ = \mathcal{F} \setminus \mathcal{F}_i^*$
  instead of $(\mathcal{F} \setminus \mathbb{Z}_i) \setminus \mathcal{F}_i^*$; `Defs.lean` defines
  the subsequent-frozen set `weightNonIncreasingFrozen` restricting to $f > i$, while
  `CosetFramework.lean` records the counterexample for the literal formula. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix TauCeti InformationTheory
open scoped BigOperators

/-! ### Section II-A & II-B: Integer Intervals, Binary Expansions, and Weight Counts -/

/-- Integer interval finset $\mathbb{Z}_{a:b} = \{k \in \mathrm{Fin}(2^n) \mid a \le k < b\}$. -/
def finRangeInterval (n a b : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b

theorem finRangeInterval_def (n a b : ℕ) :
    finRangeInterval n a b = Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b := (rfl)

@[simp, grind =] theorem mem_finRangeInterval {n a b : ℕ} {k : Fin (2 ^ n)} :
    k ∈ finRangeInterval n a b ↔ a ≤ k.1 ∧ k.1 < b := by simp [finRangeInterval]

/-- Initial integer interval $\mathbb{Z}_b = \mathbb{Z}_{0:b}$. -/
def finInitialInterval (n b : ℕ) : Finset (Fin (2 ^ n)) := finRangeInterval n 0 b

theorem finInitialInterval_def (n b : ℕ) :
    finInitialInterval n b = finRangeInterval n 0 b := (rfl)

@[simp, grind =] theorem mem_finInitialInterval {n b : ℕ} {k : Fin (2 ^ n)} :
    k ∈ finInitialInterval n b ↔ k.1 < b := by simp [finInitialInterval]

@[simp] theorem finInitialInterval_zero (n : ℕ) : finInitialInterval n 0 = ∅ := by ext k; simp

@[simp] theorem finInitialInterval_two_pow (n : ℕ) :
    finInitialInterval n (2 ^ n) = Finset.univ := by ext k; simp [k.2]

private theorem equivBitIndices_eq_filter_range {n : ℕ} (i : Fin (2 ^ n)) :
    Finset.equivBitIndices i.1 = (Finset.range n).filter fun l ↦ i.1.testBit l = true := by
  ext l
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
    Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hl ↦ ⟨?_, hl⟩, fun h ↦ h.2⟩
  by_contra hnl
  have hlt : i.1 < 2 ^ l := i.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hnl))
  rw [Nat.testBit_lt_two_pow hlt] at hl
  exact Bool.false_ne_true hl

/-- Binary expansion identity $i = \sum_{l=0}^{n-1} i_{(l)} 2^l$ for $i \in \mathrm{Fin}(2^n)$. -/
theorem val_eq_sum_testBit_two_pow {n : ℕ} (i : Fin (2 ^ n)) :
    i.1 = ∑ l ∈ Finset.range n, (if i.1.testBit l then 1 else 0) * 2 ^ l := by
  calc
    i.1 = ∑ l ∈ Finset.equivBitIndices i.1, 2 ^ l :=
      (Finset.equivBitIndices.symm_apply_apply i.1).symm
    _ = ∑ l ∈ (Finset.range n).filter (fun l ↦ i.1.testBit l = true), 2 ^ l := by
      rw [equivBitIndices_eq_filter_range i]
    _ = ∑ l ∈ Finset.range n, if i.1.testBit l = true then 2 ^ l else 0 := Finset.sum_filter _ _
    _ = ∑ l ∈ Finset.range n, (if i.1.testBit l then 1 else 0) * 2 ^ l :=
      Finset.sum_congr rfl fun l _ ↦ by cases i.1.testBit l <;> simp

/-- Binary Hamming weight identity $\mathrm{wt}(i) = \sum_{l=0}^{n-1} i_{(l)}$ for
$i \in \mathrm{Fin}(2^n)$. -/
theorem popcount_eq_sum_testBit_range {n : ℕ} (i : Fin (2 ^ n)) :
    i.1.popcount = ∑ l ∈ Finset.range n, if i.1.testBit l then 1 else 0 := by
  rw [Nat.popcount_def, equivBitIndices_eq_filter_range i, Finset.card_filter]

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private theorem zmod_two_ne_one_iff_eq_zero (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

/-- Minimum distance of a binary linear block code equals the minimum Hamming weight among nonzero
codewords. -/
theorem hammingMinDist_linearCode_eq_sInf_hammingNorm {N : ℕ}
    (C : LinearCode (ZMod 2) (Fin N)) :
    Set.hammingMinDist (C : Set (Fin N → ZMod 2)) =
      sInf {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} :=
  Set.hammingMinDist_eq_sInf_hammingNorm (E := C.toAddSubgroup)

/-- Finite-codeword cardinality formula for the weight spectrum entry $A_w(\mathcal{C})$. -/
theorem weightDistribution_linearCode_eq_card_filter {N : ℕ}
    (C : LinearCode (ZMod 2) (Fin N)) (w : ℕ) :
    (C : Set (Fin N → ZMod 2)).weightDistribution w =
      ((Set.toFinite (C : Set (Fin N → ZMod 2))).toFinset.filter
        fun c ↦ hammingNorm c = w).card :=
  Set.weightDistribution_eq_card_filter (Set.toFinite (C : Set (Fin N → ZMod 2))) w

/-! ### Section II-D: Pre-Transformed Polar Codes (PTPCs) -/

/-- A $2^n \times 2^n$ matrix $T$ over $\mathbb{F}_2$ is a valid PTPC pre-transform matrix for
rate-profile $\mathcal{I}$ if it is upper-triangular and has unit diagonal entries on
$\mathcal{I}$. -/
def IsPreTransformMatrix {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : Prop :=
  T.IsUpperTriangular ∧ ∀ i ∈ I, T i i = 1

/-- A pre-transformation matrix $T$ is systematic for rate-profile $\mathcal{I}$ if it satisfies
`IsPreTransformMatrix I T` and all off-diagonal entries within $\mathcal{I} \times \mathcal{I}$
vanish. -/
def IsSystematicPreTransform {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : Prop :=
  IsPreTransformMatrix I T ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T i j = 0

/-- Frozen channel set $\mathcal{F} = \mathbb{Z}_{2^n} \setminus \mathcal{I}$. -/
def frozenSet {n : ℕ} (I : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) := Finset.univ \ I

/-- Rate-profiled message vector $v \in \mathbb{F}_2^{2^n}$ placing message $m$ on $\mathcal{I}$
and $0$ on $\mathcal{F}$. -/
def rateProfileVec {n : ℕ} (I : Finset (Fin (2 ^ n))) (m : I → ZMod 2) :
    Fin (2 ^ n) → ZMod 2 := fun i ↦ if h : i ∈ I then m ⟨i, h⟩ else 0

/-- Pre-transformed message $u = v T$ (Eq. `eq:precoder`). -/
def ptpcPreTransform {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (m : I → ZMod 2) :
    Fin (2 ^ n) → ZMod 2 := rateProfileVec I m ᵥ* T

/-- Dynamic frozen channel set
$\mathcal{D} = \{d \in \mathcal{F} \mid \exists i \in \mathcal{I},\, T_{i, d} = 1\}$. -/
def dynamicFrozenSet {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : Finset (Fin (2 ^ n)) :=
  (frozenSet I).filter fun d ↦ ∃ i ∈ I, T i d = 1

/-- Static frozen channel set $\mathcal{F} \setminus \mathcal{D}$. -/
def staticFrozenSet {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : Finset (Fin (2 ^ n)) :=
  frozenSet I \ dynamicFrozenSet I T

/-- Generator matrix $(T G_{2^n})_{\mathcal{I}}$ of the PTPC $\mathcal{P}(\mathcal{I}, T)$. -/
def ptpcGeneratorMatrix {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : Matrix I (Fin (2 ^ n)) (ZMod 2) :=
  (T * polarTransformMatrix n).submatrix Subtype.val id

/-- Pre-transformed polar code $\mathcal{P}(\mathcal{I}, T) \le \mathbb{F}_2^{2^n}$. -/
def ptpcCode (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  (ptpcGeneratorMatrix I T).generatedBy

theorem ptpcCode_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    ptpcCode n I T = (ptpcGeneratorMatrix I T).generatedBy := (rfl)

/-- `ptpcGeneratorMatrix I T` is a generator matrix for `ptpcCode n I T`. -/
theorem isGeneratorMatrix_ptpcGeneratorMatrix (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    (ptpcCode n I T).IsGeneratorMatrix (ptpcGeneratorMatrix I T) :=
  isGeneratorMatrix_generatedBy (ptpcGeneratorMatrix I T)

@[simp] theorem ptpcCode_one_eq_polarCode (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    ptpcCode n I 1 = polarCode n I := by
  rw [ptpcCode_def, ptpcGeneratorMatrix, Matrix.one_mul, ← polarGeneratorMatrix_def,
    polarCode_def]

section PTPCProps

variable {n : ℕ} (I : Finset (Fin (2 ^ n))) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))

theorem isPreTransformMatrix_def :
    IsPreTransformMatrix I T = (T.IsUpperTriangular ∧ ∀ i ∈ I, T i i = 1) := (rfl)
theorem isSystematicPreTransform_def :
    IsSystematicPreTransform I T =
      (IsPreTransformMatrix I T ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T i j = 0) := (rfl)

@[simp] theorem isPreTransformMatrix_one : IsPreTransformMatrix I 1 :=
  ⟨fun _ _ hij ↦ Matrix.one_apply_ne hij.ne', fun _ _ ↦ Matrix.one_apply_eq _⟩

@[simp] theorem isSystematicPreTransform_one : IsSystematicPreTransform I 1 :=
  ⟨isPreTransformMatrix_one I, fun _ _ _ _ hij ↦ Matrix.one_apply_ne hij⟩

theorem frozenSet_def : frozenSet I = Finset.univ \ I := (rfl)
@[simp] theorem card_frozenSet : (frozenSet I).card = 2 ^ n - I.card := by
  rw [frozenSet_def, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
    Fintype.card_fin]

theorem rateProfileVec_def (m : I → ZMod 2) :
    rateProfileVec I m = fun i ↦ if h : i ∈ I then m ⟨i, h⟩ else 0 := (rfl)
theorem rateProfileVec_apply (m : I → ZMod 2) (i : Fin (2 ^ n)) :
    rateProfileVec I m i = if h : i ∈ I then m ⟨i, h⟩ else 0 := (rfl)
@[simp, grind =] theorem rateProfileVec_apply_mem (m : I → ZMod 2) {i : Fin (2 ^ n)}
    (hi : i ∈ I) : rateProfileVec I m i = m ⟨i, hi⟩ := by simp [rateProfileVec, hi]
@[simp, grind =] theorem rateProfileVec_apply_notMem (m : I → ZMod 2) {i : Fin (2 ^ n)}
    (hi : i ∉ I) : rateProfileVec I m i = 0 := by simp [rateProfileVec, hi]
@[simp] theorem rateProfileVec_zero : rateProfileVec I 0 = 0 := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

theorem ptpcPreTransform_def (m : I → ZMod 2) :
    ptpcPreTransform I T m = rateProfileVec I m ᵥ* T := (rfl)
theorem ptpcPreTransform_apply (m : I → ZMod 2) (j : Fin (2 ^ n)) :
    ptpcPreTransform I T m j = ∑ i : Fin (2 ^ n), rateProfileVec I m i * T i j := (rfl)

/-- Pre-transformed message identity $u = v T = m T_{\mathcal{I}}$. -/
theorem ptpcPreTransform_eq_submatrix_vecMul (m : I → ZMod 2) :
    ptpcPreTransform I T m = m ᵥ* T.submatrix Subtype.val id := by
  ext j
  simp only [ptpcPreTransform_apply, vecMul, dotProduct, submatrix_apply, id_eq]
  calc
    ∑ i : Fin (2 ^ n), rateProfileVec I m i * T i j
      = ∑ i ∈ I, rateProfileVec I m i * T i j :=
        (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hi]).symm
    _ = ∑ r ∈ I.attach, rateProfileVec I m r.1 * T r.1 j :=
        (Finset.sum_attach I fun i ↦ rateProfileVec I m i * T i j).symm
    _ = ∑ r : I, m r * T r.1 j := by
        rw [Finset.univ_eq_attach]; exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]

theorem dynamicFrozenSet_def :
    dynamicFrozenSet I T = (frozenSet I).filter fun d ↦ ∃ i ∈ I, T i d = 1 := (rfl)
theorem dynamicFrozenSet_subset_frozenSet : dynamicFrozenSet I T ⊆ frozenSet I :=
  Finset.filter_subset _ _
theorem staticFrozenSet_def : staticFrozenSet I T = frozenSet I \ dynamicFrozenSet I T := (rfl)

theorem ptpcGeneratorMatrix_def :
    ptpcGeneratorMatrix I T = (T * polarTransformMatrix n).submatrix Subtype.val id := (rfl)
@[simp, grind =] theorem ptpcGeneratorMatrix_apply (r : I) (j : Fin (2 ^ n)) :
    ptpcGeneratorMatrix I T r j = (T * polarTransformMatrix n) r.1 j := (rfl)
@[simp, grind =] theorem ptpcGeneratorMatrix_row (r : I) :
    (ptpcGeneratorMatrix I T).row r = (T * polarTransformMatrix n).row r.1 := (rfl)
@[simp] theorem ptpcGeneratorMatrix_one : ptpcGeneratorMatrix I 1 = polarGeneratorMatrix I := by
  rw [ptpcGeneratorMatrix_def, Matrix.one_mul, polarGeneratorMatrix_def]

/-- Encoding $m$ with `ptpcGeneratorMatrix I T` equals applying `ptpcPreTransform I T m` followed
by Arıkan's polar transform $G_{2^n}$. -/
theorem vecMul_ptpcGeneratorMatrix (m : I → ZMod 2) :
    m ᵥ* ptpcGeneratorMatrix I T = ptpcPreTransform I T m ᵥ* polarTransformMatrix n := by
  rw [ptpcPreTransform_def, vecMul_vecMul]; ext j
  simp only [ptpcGeneratorMatrix_apply, vecMul, dotProduct]
  calc
    ∑ r : I, m r * (T * polarTransformMatrix n) r.1 j
      = ∑ r ∈ I.attach, rateProfileVec I m r.1 * (T * polarTransformMatrix n) r.1 j := by
        rw [Finset.univ_eq_attach]; exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    _ = ∑ i ∈ I, rateProfileVec I m i * (T * polarTransformMatrix n) i j :=
        Finset.sum_attach I fun i ↦ rateProfileVec I m i * (T * polarTransformMatrix n) i j
    _ = ∑ i : Fin (2 ^ n), rateProfileVec I m i * (T * polarTransformMatrix n) i j :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hi]

end PTPCProps

section PTPCImplicit

variable {n : ℕ} {I : Finset (Fin (2 ^ n))} {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}

@[grind =] theorem isPreTransformMatrix_iff :
    IsPreTransformMatrix I T ↔ T.IsUpperTriangular ∧ ∀ i ∈ I, T i i = 1 := Iff.rfl
theorem IsPreTransformMatrix.isUpperTriangular (hT : IsPreTransformMatrix I T) :
    T.IsUpperTriangular := hT.1
theorem IsPreTransformMatrix.diag_eq_one (hT : IsPreTransformMatrix I T) {i : Fin (2 ^ n)}
    (hi : i ∈ I) : T i i = 1 := hT.2 i hi
theorem IsPreTransformMatrix.apply_eq_zero_of_lt (hT : IsPreTransformMatrix I T)
    {i j : Fin (2 ^ n)} (hij : j < i) : T i j = 0 := hT.1 hij

@[grind =] theorem isSystematicPreTransform_iff :
    IsSystematicPreTransform I T ↔
      IsPreTransformMatrix I T ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T i j = 0 := Iff.rfl
theorem IsSystematicPreTransform.isPreTransformMatrix (hT : IsSystematicPreTransform I T) :
    IsPreTransformMatrix I T := hT.1

@[simp, grind =] theorem mem_frozenSet {i : Fin (2 ^ n)} : i ∈ frozenSet I ↔ i ∉ I := by
  simp [frozenSet]

/-- For a systematic pre-transformation matrix $T$, the pre-transformed bit $u_i$ at any
information position $i \in \mathcal{I}$ equals the message bit $m_i$. -/
theorem ptpcPreTransform_apply_of_isSystematicPreTransform (hT : IsSystematicPreTransform I T)
    (m : I → ZMod 2) {i : Fin (2 ^ n)} (hi : i ∈ I) :
    ptpcPreTransform I T m i = m ⟨i, hi⟩ := by
  rw [ptpcPreTransform_eq_submatrix_vecMul]
  simp only [vecMul, dotProduct, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · rw [hT.1.diag_eq_one hi, mul_one]
  · intro r _ hne; rw [hT.2 r.1 r.2 i hi (fun h ↦ hne (Subtype.ext h)), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Causal dynamic-frozen bit expansion: for upper-triangular $T$ and frozen index
$f \notin \mathcal{I}$, $u_f = \sum_{h < f} v_h T_{h, f}$. -/
theorem ptpcPreTransform_eq_sum_lt_of_notMem (hT : T.IsUpperTriangular) (m : I → ZMod 2)
    {f : Fin (2 ^ n)} (hf : f ∉ I) :
    ptpcPreTransform I T m f =
      ∑ h ∈ Finset.univ.filter (· < f), rateProfileVec I m h * T h f := by
  rw [ptpcPreTransform_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro h _ hnotlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotlt
  rcases eq_or_lt_of_le hnotlt with rfl | hgt
  · simp [hf]
  · rw [hT hgt, mul_zero]

@[simp, grind =] theorem mem_dynamicFrozenSet {d : Fin (2 ^ n)} :
    d ∈ dynamicFrozenSet I T ↔ d ∉ I ∧ ∃ i ∈ I, T i d = 1 := by simp [dynamicFrozenSet]

@[simp] theorem dynamicFrozenSet_one (I : Finset (Fin (2 ^ n))) : dynamicFrozenSet I 1 = ∅ := by
  ext d; simp only [mem_dynamicFrozenSet, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro hd i hi hid
  have heq : i = d := by
    by_contra hne; rw [Matrix.one_apply_ne hne] at hid; exact zero_ne_one hid
  exact hd (heq ▸ hi)

@[simp, grind =] theorem mem_staticFrozenSet {f : Fin (2 ^ n)} :
    f ∈ staticFrozenSet I T ↔ f ∉ I ∧ ∀ i ∈ I, T i f = 0 := by
  simp only [staticFrozenSet, Finset.mem_sdiff, mem_frozenSet, mem_dynamicFrozenSet, not_and,
    not_exists]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun i hi ↦ (zmod_two_ne_one_iff_eq_zero _).mp (h hf i hi)⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun _ i hi h1 ↦ one_ne_zero (h1.symm.trans (h i hi))⟩⟩

/-- Static frozen positions remain identically fixed to $0$ for all messages $m$. -/
theorem ptpcPreTransform_eq_zero_of_mem_staticFrozenSet (m : I → ZMod 2) {f : Fin (2 ^ n)}
    (hf : f ∈ staticFrozenSet I T) : ptpcPreTransform I T m f = 0 := by
  rw [mem_staticFrozenSet] at hf; rw [ptpcPreTransform_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · rw [hf.2 i hi, mul_zero]
  · rw [rateProfileVec_apply_notMem I m hi, zero_mul]

/-- Characterization of PTPC codewords via pre-transformed polar encoding. -/
theorem mem_ptpcCode_iff {c : Fin (2 ^ n) → ZMod 2} :
    c ∈ ptpcCode n I T ↔
      ∃ m : I → ZMod 2, ptpcPreTransform I T m ᵥ* polarTransformMatrix n = c := by
  rw [ptpcCode_def, mem_generatedBy_iff]
  exact exists_congr fun m ↦ by rw [vecMul_ptpcGeneratorMatrix]

@[simp] theorem ptpcCode_empty (n : ℕ) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    ptpcCode n ∅ T = ⊥ := by
  ext c; rw [Submodule.mem_bot, mem_ptpcCode_iff]
  refine ⟨?_, fun h ↦ ⟨0, by subst h; simp [ptpcPreTransform_def]⟩⟩
  rintro ⟨m, rfl⟩
  have hv : rateProfileVec ∅ m = 0 := by ext i; simp
  simp [ptpcPreTransform_def, hv]

/-- Under `IsPreTransformMatrix I T`, `ptpcPreTransform I T` is injective. -/
theorem ptpcPreTransform_injective (hT : IsPreTransformMatrix I T) :
    Function.Injective (ptpcPreTransform I T) := by
  intro m₁ m₂ heq; by_contra hne
  have hex : ∃ r : I, (m₁ - m₂) r ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  let S : Finset (Fin (2 ^ n)) := I.filter fun i ↦ rateProfileVec I (m₁ - m₂) i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := hex
    exact ⟨r.1, Finset.mem_filter.mpr ⟨r.2, by simpa [r.2] using hr⟩⟩
  let i₀ := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  rw [Finset.mem_filter] at hi₀_mem
  have hv_diff : rateProfileVec I (m₁ - m₂) = rateProfileVec I m₁ - rateProfileVec I m₂ := by
    ext i; by_cases hi : i ∈ I <;> simp [hi]
  have hu_zero : (rateProfileVec I (m₁ - m₂) ᵥ* T) i₀ = 0 := by
    rw [hv_diff, sub_vecMul]; exact sub_eq_zero.mpr (congrFun heq i₀)
  have hsum : (rateProfileVec I (m₁ - m₂) ᵥ* T) i₀ = rateProfileVec I (m₁ - m₂) i₀ := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_eq_single i₀]
    · rw [hT.diag_eq_one hi₀_mem.1, mul_one]
    · intro k _ hk_ne
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · by_cases hkI : k ∈ I
        · have hkS : k ∉ S := fun hkS ↦ not_le_of_gt hlt (Finset.min'_le S k hkS)
          have hvk0 : rateProfileVec I (m₁ - m₂) k = 0 := by
            by_contra hvk; exact hkS (Finset.mem_filter.mpr ⟨hkI, hvk⟩)
          rw [hvk0, zero_mul]
        · rw [rateProfileVec_apply_notMem _ _ hkI, zero_mul]
      · rw [hT.apply_eq_zero_of_lt hgt, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  exact hi₀_mem.2 (hsum.symm.trans hu_zero)

/-- Under `IsPreTransformMatrix I T`, the rows of `ptpcGeneratorMatrix I T` are linearly
independent over $\mathbb{F}_2$. -/
theorem ptpcGeneratorMatrix_row_linearIndependent (hT : IsPreTransformMatrix I T) :
    LinearIndependent (ZMod 2) (ptpcGeneratorMatrix I T).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hvec : a ᵥ* ptpcGeneratorMatrix I T = 0 := by
    ext j; simpa [vecMul, dotProduct] using congrFun ha j
  rw [vecMul_ptpcGeneratorMatrix] at hvec
  have hu0 : ptpcPreTransform I T a = 0 := by
    calc
      ptpcPreTransform I T a
        = (ptpcPreTransform I T a ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n :=
          (vecMul_polarTransformMatrix_vecMul n _).symm
      _ = 0 ᵥ* polarTransformMatrix n := by rw [hvec]
      _ = 0 := zero_vecMul _
  have ha0 : a = 0 := ptpcPreTransform_injective hT (by simpa [ptpcPreTransform_def] using hu0)
  exact congrFun ha0

/-- Under `IsPreTransformMatrix I T`, `ptpcCode n I T` has dimension $\lvert\mathcal{I}\rvert$
over $\mathbb{F}_2$. -/
theorem finrank_ptpcCode (hT : IsPreTransformMatrix I T) :
    Module.finrank (ZMod 2) (ptpcCode n I T) = I.card := by
  rw [← Fintype.card_coe,
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (isGeneratorMatrix_ptpcGeneratorMatrix n I T)
      (ptpcGeneratorMatrix_row_linearIndependent hT)]

/-- Under `IsPreTransformMatrix I T`, `ptpcCode n I T` has cardinality
$2^{\lvert\mathcal{I}\rvert}$. -/
theorem card_ptpcCode (hT : IsPreTransformMatrix I T) :
    Nat.card (ptpcCode n I T) = 2 ^ I.card := by
  have hequiv :=
    ((isGeneratorMatrix_ptpcGeneratorMatrix n I T).encodingEquiv
      (ptpcGeneratorMatrix_row_linearIndependent hT)).toEquiv
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_coe]

theorem ptpcCode_eq_bot_iff (hT : IsPreTransformMatrix I T) : ptpcCode n I T = ⊥ ↔ I = ∅ := by
  refine ⟨fun hbot ↦ ?_, fun h ↦ h ▸ ptpcCode_empty n T⟩
  have hrank := finrank_ptpcCode hT
  rw [hbot, finrank_bot] at hrank
  exact Finset.card_eq_zero.mp hrank.symm

/-- Injectivity of the full PTPC encoder $m \mapsto (m T_{\mathcal{I}}) G_{2^n}$. -/
theorem ptpcEncode_injective (hT : IsPreTransformMatrix I T) :
    Function.Injective
      (fun m : I → ZMod 2 ↦ ptpcPreTransform I T m ᵥ* polarTransformMatrix n) := by
  intro m₁ m₂ heq; dsimp only at heq
  apply ptpcPreTransform_injective hT
  calc
    ptpcPreTransform I T m₁
      = (ptpcPreTransform I T m₁ ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n :=
        (vecMul_polarTransformMatrix_vecMul n _).symm
    _ = (ptpcPreTransform I T m₂ ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n := by
        rw [heq]
    _ = ptpcPreTransform I T m₂ := vecMul_polarTransformMatrix_vecMul n _

/-- Computable message-space formula for $A_w(\mathcal{P}(\mathcal{I}, T))$. -/
theorem weightDistribution_ptpcCode_eq_card_messages (hT : IsPreTransformMatrix I T) (w : ℕ) :
    (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)).weightDistribution w =
      (Finset.univ.filter fun m : I → ZMod 2 ↦
        hammingNorm (ptpcPreTransform I T m ᵥ* polarTransformMatrix n) = w).card := by
  classical
  rw [weightDistribution_linearCode_eq_card_filter]; symm
  refine Finset.card_bij (fun (m : I → ZMod 2) _ ↦
      ptpcPreTransform I T m ᵥ* polarTransformMatrix n) ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_filter] at hm ⊢
    exact ⟨Set.Finite.mem_toFinset _ |>.mpr (mem_ptpcCode_iff.mpr ⟨m, rfl⟩), hm.2⟩
  · intro m₁ _ m₂ _ heq; exact ptpcEncode_injective hT heq
  · intro c hc; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
    obtain ⟨m, rfl⟩ := mem_ptpcCode_iff.mp hc.1
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩, rfl⟩

/-- Under `IsPreTransformMatrix I T` and nonempty `I`, the minimum Hamming distance of
`ptpcCode n I T` equals the minimum codeword weight over nonzero messages. -/
theorem hammingMinDist_ptpcCode_eq_inf'_messages (hT : IsPreTransformMatrix I T)
    (hI : I.Nonempty) :
    Set.hammingMinDist (ptpcCode n I T : Set (Fin (2 ^ n) → ZMod 2)) =
      (Finset.univ.erase (0 : I → ZMod 2)).inf'
        (by
          obtain ⟨i₀, hi₀⟩ := hI
          let e₀ : I → ZMod 2 := Pi.single ⟨i₀, hi₀⟩ 1
          refine ⟨e₀, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ e₀⟩⟩
          simpa [e₀] using congrFun h ⟨i₀, hi₀⟩)
        (fun m ↦ hammingNorm (ptpcPreTransform I T m ᵥ* polarTransformMatrix n)) := by
  have hne : (Finset.univ.erase (0 : I → ZMod 2)).Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hI
    let e₀ : I → ZMod 2 := Pi.single ⟨i₀, hi₀⟩ 1
    refine ⟨e₀, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ e₀⟩⟩
    simpa [e₀] using congrFun h ⟨i₀, hi₀⟩
  have hbot : (ptpcCode n I T).toAddSubgroup ≠ ⊥ := fun h ↦
    hI.ne_empty ((ptpcCode_eq_bot_iff hT).mp (by ext x; exact AddSubgroup.ext_iff.mp h x))
  apply le_antisymm
  · obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' hne
      (fun m : I → ZMod 2 ↦ hammingNorm (ptpcPreTransform I T m ᵥ* polarTransformMatrix n))
    rw [heq]
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hc0 : ptpcPreTransform I T m ᵥ* polarTransformMatrix n ≠ 0 := fun hc ↦
      hm0 (ptpcEncode_injective hT (by simpa [ptpcPreTransform_def] using hc))
    exact Set.hammingMinDist_le_hammingNorm (ptpcCode n I T).zero_mem
      (mem_ptpcCode_iff.mpr ⟨m, rfl⟩) hc0
  · change _ ≤ Set.hammingMinDist ((ptpcCode n I T).toAddSubgroup : Set (Fin (2 ^ n) → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hbot]
    intro c hc hc0
    obtain ⟨m, rfl⟩ := mem_ptpcCode_iff.mp hc
    have hm0 : m ≠ 0 := fun hm ↦ hc0 (by subst hm; simp [ptpcPreTransform_def])
    exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩)

end PTPCImplicit

/-- **Universal Systematic PTPC Representation** (Footnote 1): every binary linear block code
$\mathcal{C} \le \mathbb{F}_2^{2^n}$ is equal to an equivalent systematic pre-transformed polar
code $\mathcal{P}(\mathcal{I}, T)$. -/
theorem exists_ptpcCode_eq_of_linearCode (n : ℕ)
    (C : LinearCode (ZMod 2) (Fin (2 ^ n))) :
    ∃ (I : Finset (Fin (2 ^ n))) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)),
      IsSystematicPreTransform I T ∧ ptpcCode n I T = C := by
  classical
  let U : Submodule (ZMod 2) (Fin (2 ^ n) → ZMod 2) :=
    C.comap (polarTransformMatrix n).vecMulLinear
  let I : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun i ↦ ∃ u ∈ U, u i = 1 ∧ ∀ k < i, u k = 0
  have hpivot : ∀ i ∈ I, ∃ u ∈ U, u i = 1 ∧ ∀ k < i, u k = 0 := fun i hi ↦ by simpa [I] using hi
  have hcanon : ∀ i ∈ I, ∀ b : ℕ,
      ∃ v ∈ U, v i = 1 ∧ (∀ k < i, v k = 0) ∧
        (∀ j ∈ I, i < j → j.1 < b → v j = 0) := by
    intro i hi b
    induction b with
    | zero =>
      obtain ⟨u, huU, hui, huk⟩ := hpivot i hi
      exact ⟨u, huU, hui, huk, fun _ _ _ hjb ↦ (Nat.not_lt_zero _ hjb).elim⟩
    | succ b ih =>
      obtain ⟨v, hvU, hvi, hvk, hvj⟩ := ih
      by_cases hb : b < 2 ^ n
      · let j₀ : Fin (2 ^ n) := ⟨b, hb⟩
        by_cases hcond : j₀ ∈ I ∧ i < j₀ ∧ v j₀ = 1
        · obtain ⟨w, hwU, hwj₀, hwk⟩ := hpivot j₀ hcond.1
          refine ⟨v + w, U.add_mem hvU hwU, ?_, ?_, ?_⟩
          · rw [Pi.add_apply, hvi, hwk i hcond.2.1, add_zero]
          · intro k hki; rw [Pi.add_apply, hvk k hki, hwk k (hki.trans hcond.2.1), add_zero]
          · intro j hjI hij hjb
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjb) with hjlt | hjeq
            · have hjj₀ : j < j₀ := hjlt
              rw [Pi.add_apply, hvj j hjI hij hjlt, hwk j hjj₀, add_zero]
            · subst j₀; have hj_eq : j = ⟨b, hb⟩ := Fin.ext hjeq; subst hj_eq
              rw [Pi.add_apply, hcond.2.2, hwj₀]; decide
        · refine ⟨v, hvU, hvi, hvk, fun j hjI hij hjb ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjb) with hjlt | hjeq
          · exact hvj j hjI hij hjlt
          · have hj_eq : j = j₀ := Fin.ext hjeq; subst hj_eq
            exact (zmod_two_ne_one_iff_eq_zero (v j₀)).mp fun h1 ↦ hcond ⟨hjI, hij, h1⟩
      · exact ⟨v, hvU, hvi, hvk, fun j hjI hij _ ↦
          hvj j hjI hij (j.2.trans_le (Nat.le_of_not_lt hb))⟩
  have hsys_vec : ∀ i ∈ I, ∃ v ∈ U, v i = 1 ∧ (∀ k < i, v k = 0) ∧
      (∀ j ∈ I, i ≠ j → v j = 0) := fun i hi ↦ by
    obtain ⟨v, hvU, hvi, hvk, hvj⟩ := hcanon i hi (2 ^ n)
    exact ⟨v, hvU, hvi, hvk, fun j hjI hij ↦
      (lt_or_gt_of_ne hij).elim (fun hlt ↦ hvj j hjI hlt j.2) (fun hgt ↦ hvk j hgt)⟩
  let rowFn : Fin (2 ^ n) → Fin (2 ^ n) → ZMod 2 := fun i ↦
    if hi : i ∈ I then Classical.choose (hsys_vec i hi) else Pi.single i (1 : ZMod 2)
  let T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) := Matrix.of rowFn
  have hrow_spec : ∀ i (hi : i ∈ I), T.row i ∈ U ∧ T i i = 1 ∧
      (∀ k < i, T i k = 0) ∧ (∀ j ∈ I, i ≠ j → T i j = 0) := fun i hi ↦ by
    have hspec := Classical.choose_spec (hsys_vec i hi)
    have hTeq : T.row i = Classical.choose (hsys_vec i hi) := by
      ext j; change rowFn i j = _; simp [rowFn, hi]
    exact ⟨hTeq ▸ hspec.1, by simpa [← hTeq] using hspec.2.1,
      fun k hk ↦ by simpa [← hTeq] using hspec.2.2.1 k hk,
      fun j hj hij ↦ by simpa [← hTeq] using hspec.2.2.2 j hj hij⟩
  have hT_sys : IsSystematicPreTransform I T := by
    refine ⟨⟨?_, fun i hi ↦ (hrow_spec i hi).2.1⟩,
      fun i hi j hj hij ↦ (hrow_spec i hi).2.2.2 j hj hij⟩
    intro i j hij; change j < i at hij
    by_cases hi : i ∈ I
    · exact (hrow_spec i hi).2.2.1 j hij
    · change rowFn i j = 0
      simp [rowFn, hi, hij.ne]
  refine ⟨I, T, hT_sys, le_antisymm ?_ ?_⟩
  · rw [ptpcCode_def, generatedBy_le_iff]; intro r
    have hmul : (ptpcGeneratorMatrix I T).row r = T.row r.1 ᵥ* polarTransformMatrix n := rfl
    rw [hmul]; exact (hrow_spec r.1 r.2).1
  · intro c hc
    let u := c ᵥ* polarTransformMatrix n
    have hu_enc : u ᵥ* polarTransformMatrix n = c := vecMul_polarTransformMatrix_vecMul n c
    have huU : u ∈ U := by change u ᵥ* polarTransformMatrix n ∈ C; rw [hu_enc]; exact hc
    let m : I → ZMod 2 := fun r ↦ u r.1
    let w : Fin (2 ^ n) → ZMod 2 := u + ptpcPreTransform I T m
    have hptU : ptpcPreTransform I T m ∈ U := by
      rw [ptpcPreTransform_eq_submatrix_vecMul]
      have hsum : m ᵥ* T.submatrix Subtype.val id = ∑ r : I, m r • T.row r.1 := by
        ext j; simp [vecMul, dotProduct]
      rw [hsum]; exact U.sum_mem fun r _ ↦ U.smul_mem (m r) (hrow_spec r.1 r.2).1
    have hwU : w ∈ U := U.add_mem huU hptU
    have hw_piv : ∀ j ∈ I, w j = 0 := fun j hj ↦ by
      change u j + ptpcPreTransform I T m j = 0
      rw [ptpcPreTransform_apply_of_isSystematicPreTransform hT_sys m hj]
      exact CharTwo.add_self_eq_zero (u j)
    have hw0 : w = 0 := by
      by_contra hw_ne
      let S : Finset (Fin (2 ^ n)) := Finset.univ.filter fun k ↦ w k ≠ 0
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hw_ne
      have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
      let j₀ := S.min' hS
      have hj₀S : j₀ ∈ S := Finset.min'_mem S hS
      rw [Finset.mem_filter] at hj₀S
      have hj₀1 : w j₀ = 1 :=
        (zmod_two_eq_zero_or_one (w j₀)).elim (fun h0 ↦ (hj₀S.2 h0).elim) id
      have hj₀_min : ∀ k < j₀, w k = 0 := fun k hk ↦ by
        by_contra hwk
        exact not_le_of_gt hk
          (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk⟩))
      exact hj₀S.2
        (hw_piv j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨w, hwU, hj₀1, hj₀_min⟩⟩))
    have hu_eq : ptpcPreTransform I T m = u := by
      ext j
      have hj : u j + ptpcPreTransform I T m j = 0 := congrFun hw0 j
      simpa [← add_assoc, CharTwo.add_self_eq_zero] using congrArg (fun x ↦ u j + x) hj
    exact mem_ptpcCode_iff.mpr ⟨m, by rw [hu_eq, hu_enc]⟩

/-! ### Section II-D.1, II-D.2 & II-D.3: CRC-Aided, PAC, and Row-Merged Specializations -/

/-- A systematic pre-transformation matrix $T$ represents a $q$-bit CRC-aided polar code over an
extended $(K + q)$-channel profile $\mathcal{I}_{\mathrm{ext}}$ if $\mathcal{I}$ drops the $q$
largest synthetic channels $C$ of $\mathcal{I}_{\mathrm{ext}}$ and turns all dynamic frozen
positions into check positions inside $C$. -/
def IsCrcAidedPreTransform {n : ℕ} (I C : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : Prop :=
  Disjoint I C ∧ (∀ i ∈ I, ∀ c ∈ C, i < c) ∧ IsSystematicPreTransform I T ∧
    dynamicFrozenSet I T ⊆ C

theorem isCrcAidedPreTransform_def {n : ℕ} (I C : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    IsCrcAidedPreTransform I C T =
      (Disjoint I C ∧ (∀ i ∈ I, ∀ c ∈ C, i < c) ∧ IsSystematicPreTransform I T ∧
        dynamicFrozenSet I T ⊆ C) := (rfl)

/-- Every CRC-aided polar code over $(\mathcal{I}, C, T)$ is a subcode of the plain polar code on
the extended channel set $\mathcal{I} \cup C$. -/
theorem ptpcCode_le_polarCode_union_of_isCrcAidedPreTransform {n : ℕ}
    {I C : Finset (Fin (2 ^ n))} {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}
    (hCrc : IsCrcAidedPreTransform I C T) :
    ptpcCode n I T ≤ polarCode n (I ∪ C) := by
  intro c hc
  obtain ⟨m, rfl⟩ := mem_ptpcCode_iff.mp hc
  rw [mem_polarCode_iff_exists_vecMul]
  refine ⟨ptpcPreTransform I T m, fun f hf ↦ ?_, rfl⟩
  rw [Finset.mem_union, not_or] at hf
  apply ptpcPreTransform_eq_zero_of_mem_staticFrozenSet
  rw [mem_staticFrozenSet]
  refine ⟨hf.1, fun i hi ↦ ?_⟩
  by_contra hne
  have h1 : T i f = 1 := (zmod_two_eq_zero_or_one (T i f)).resolve_left hne
  exact hf.2 (hCrc.2.2.2 (mem_dynamicFrozenSet.mpr ⟨hf.1, i, hi, h1⟩))

/-- Upper-triangular Toeplitz pre-transformation matrix of a PAC code with generator polynomial
$p(x) \in \mathbb{F}_2[x]$. -/
def pacPreTransformMatrix (n : ℕ) (p : Polynomial (ZMod 2)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then p.coeff (j.1 - i.1) else 0

theorem pacPreTransformMatrix_def (n : ℕ) (p : Polynomial (ZMod 2)) :
    pacPreTransformMatrix n p =
      Matrix.of fun i j ↦ if i.1 ≤ j.1 then p.coeff (j.1 - i.1) else 0 := (rfl)
@[simp, grind =] theorem pacPreTransformMatrix_apply (n : ℕ) (p : Polynomial (ZMod 2))
    (i j : Fin (2 ^ n)) :
    pacPreTransformMatrix n p i j = if i.1 ≤ j.1 then p.coeff (j.1 - i.1) else 0 := (rfl)

/-- The PAC pre-transformation matrix is upper-triangular for any generator polynomial $p$. -/
theorem pacPreTransformMatrix_isUpperTriangular (n : ℕ) (p : Polynomial (ZMod 2)) :
    (pacPreTransformMatrix n p).IsUpperTriangular := by
  intro i j hij; change j < i at hij; simp [pacPreTransformMatrix_apply, not_le_of_gt hij]

/-- When $p_0 = 1$, `pacPreTransformMatrix n p` is a valid PTPC pre-transformation matrix. -/
theorem isPreTransformMatrix_pacPreTransformMatrix {n : ℕ} (I : Finset (Fin (2 ^ n)))
    {p : Polynomial (ZMod 2)} (hp : p.coeff 0 = 1) :
    IsPreTransformMatrix I (pacPreTransformMatrix n p) :=
  ⟨pacPreTransformMatrix_isUpperTriangular n p, fun _ _ ↦ by simp [hp]⟩

@[simp] theorem pacPreTransformMatrix_one (n : ℕ) : pacPreTransformMatrix n 1 = 1 := by
  ext i j; rw [pacPreTransformMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hle : i.1 ≤ j.1
    · have hne : j.1 - i.1 ≠ 0 := by have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
      simp [hij, hle, Polynomial.coeff_one, hne]
    · simp [hij, hle]

/-- Validity of row-merge pairs $\mathcal{R} \subseteq \mathcal{I} \times \mathcal{F}$ with
$i < d$ for $(i, d) \in \mathcal{R}$. -/
def ValidRowMerges {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) : Prop :=
  ∀ p ∈ R, p.1 ∈ I ∧ p.2 ∉ I ∧ p.1 < p.2

theorem validRowMerges_def {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    ValidRowMerges I R = ∀ p ∈ R, p.1 ∈ I ∧ p.2 ∉ I ∧ p.1 < p.2 := (rfl)
@[grind =] theorem validRowMerges_iff {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} :
    ValidRowMerges I R ↔ ∀ p ∈ R, p.1 ∈ I ∧ p.2 ∉ I ∧ p.1 < p.2 := Iff.rfl
@[simp] theorem validRowMerges_empty {n : ℕ} (I : Finset (Fin (2 ^ n))) :
    ValidRowMerges I ∅ := by simp [validRowMerges_iff]

/-- Each dynamic frozen position $d$ is targeted by at most one information bit $i$ in
$\mathcal{R}$. -/
def DisjointFrozenTargets {n : ℕ} (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p.1 = q.1

theorem disjointFrozenTargets_def {n : ℕ} (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    DisjointFrozenTargets R = ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p.1 = q.1 := (rfl)
@[grind =] theorem disjointFrozenTargets_iff {n : ℕ}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} :
    DisjointFrozenTargets R ↔ ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p.1 = q.1 := Iff.rfl
@[simp] theorem disjointFrozenTargets_empty {n : ℕ} :
    DisjointFrozenTargets (∅ : Finset (Fin (2 ^ n) × Fin (2 ^ n))) := by
  simp [disjointFrozenTargets_iff]

/-- Pre-transformation matrix $T$ of a row-merged polar code $\mathcal{P}(\mathcal{I},
\mathcal{R})$. -/
def rowMergeMatrix {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i ∈ I ∧ i = j) ∨ (i, j) ∈ R then 1 else 0

theorem rowMergeMatrix_def {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    rowMergeMatrix I R =
      Matrix.of fun i j ↦ if (i ∈ I ∧ i = j) ∨ (i, j) ∈ R then 1 else 0 := (rfl)
@[simp, grind =] theorem rowMergeMatrix_apply {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) (i j : Fin (2 ^ n)) :
    rowMergeMatrix I R i j = if (i ∈ I ∧ i = j) ∨ (i, j) ∈ R then 1 else 0 := (rfl)

/-- Row-merged polar code $\mathcal{P}(\mathcal{I}, \mathcal{R})$. -/
def rowMergedPolarCode (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) : LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  ptpcCode n I (rowMergeMatrix I R)

theorem rowMergedPolarCode_def (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    rowMergedPolarCode n I R = ptpcCode n I (rowMergeMatrix I R) := (rfl)

@[simp] theorem rowMergedPolarCode_empty_eq_polarCode (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    rowMergedPolarCode n I ∅ = polarCode n I := by
  rw [rowMergedPolarCode_def, ptpcCode_def, polarCode_def]; congr 1; ext r j
  simp only [ptpcGeneratorMatrix_apply, polarGeneratorMatrix_apply, Matrix.mul_apply,
    rowMergeMatrix_apply, Finset.notMem_empty, or_false]
  rw [Finset.sum_eq_single r.1]
  · simp [r.2]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact (hmem (Finset.mem_univ r.1)).elim

/-- Number of binary XOR additions required to compute frozen coordinate $f$ from
$\mathcal{I}$. -/
def dynamicFrozenXorCount {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (f : Fin (2 ^ n)) : ℕ :=
  (I.filter fun h ↦ T h f = 1).card - 1

theorem dynamicFrozenXorCount_def {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (f : Fin (2 ^ n)) :
    dynamicFrozenXorCount I T f = (I.filter fun h ↦ T h f = 1).card - 1 := (rfl)

/-- Total number of binary XOR operations $N_{\mathrm{XOR}}$ required across all dynamic frozen
bits $\mathcal{D}$ of a pre-transformation $T$. -/
def totalDynamicFrozenXorCount {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) : ℕ :=
  ∑ d ∈ dynamicFrozenSet I T, dynamicFrozenXorCount I T d

theorem totalDynamicFrozenXorCount_def {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    totalDynamicFrozenXorCount I T =
      ∑ d ∈ dynamicFrozenSet I T, dynamicFrozenXorCount I T d := (rfl)

section RowMergeProps

variable {n : ℕ} {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}

/-- Under `ValidRowMerges I R`, `rowMergeMatrix I R` is a systematic pre-transformation matrix. -/
theorem isSystematicPreTransform_rowMergeMatrix (hR : ValidRowMerges I R) :
    IsSystematicPreTransform I (rowMergeMatrix I R) := by
  refine ⟨⟨?_, fun i hi ↦ by simp [hi]⟩, ?_⟩
  · intro i j hij; change j < i at hij; rw [rowMergeMatrix_apply, ite_eq_right_iff]
    rintro (⟨_, rfl⟩ | hmem)
    · exact (lt_irrefl _ hij).elim
    · exact (lt_asymm hij (hR (i, j) hmem).2.2).elim
  · intro i _ j hj hij; rw [rowMergeMatrix_apply, ite_eq_right_iff]
    rintro (⟨_, heq⟩ | hmem)
    · exact (hij heq).elim
    · exact ((hR (i, j) hmem).2.1 hj).elim

theorem isPreTransformMatrix_rowMergeMatrix (hR : ValidRowMerges I R) :
    IsPreTransformMatrix I (rowMergeMatrix I R) :=
  (isSystematicPreTransform_rowMergeMatrix hR).isPreTransformMatrix

/-- Under `ValidRowMerges I R`, `rowMergedPolarCode n I R` has dimension
$\lvert\mathcal{I}\rvert$. -/
theorem finrank_rowMergedPolarCode (hR : ValidRowMerges I R) :
    Module.finrank (ZMod 2) (rowMergedPolarCode n I R) = I.card :=
  finrank_ptpcCode (isPreTransformMatrix_rowMergeMatrix hR)

theorem card_rowMergedPolarCode (hR : ValidRowMerges I R) :
    Nat.card (rowMergedPolarCode n I R) = 2 ^ I.card :=
  card_ptpcCode (isPreTransformMatrix_rowMergeMatrix hR)

/-- The dynamic frozen set of a valid row-merged polar code is the set of second coordinates of
$\mathcal{R}$. -/
theorem dynamicFrozenSet_rowMergeMatrix (hR : ValidRowMerges I R) :
    dynamicFrozenSet I (rowMergeMatrix I R) = R.image Prod.snd := by
  ext d; simp only [mem_dynamicFrozenSet, rowMergeMatrix_apply, Finset.mem_image]
  constructor
  · rintro ⟨hdI, i, hiI, hid⟩
    have hne : i ≠ d := fun h ↦ hdI (h ▸ hiI)
    simp only [hiI, hne, and_false, false_or, ite_eq_left_iff, zero_ne_one, imp_false,
      not_not] at hid
    exact ⟨(i, d), hid, rfl⟩
  · rintro ⟨⟨i, d'⟩, hmem, rfl⟩
    have hp := hR (i, d') hmem
    exact ⟨hp.2.1, i, hp.1, by simp [hmem]⟩

/-- When `ValidRowMerges I R` and `DisjointFrozenTargets R` hold, $\lvert\mathcal{D}\rvert =
\lvert\mathcal{R}\rvert$. -/
theorem card_dynamicFrozenSet_rowMergeMatrix (hR : ValidRowMerges I R)
    (hdisj : DisjointFrozenTargets R) :
    (dynamicFrozenSet I (rowMergeMatrix I R)).card = R.card := by
  rw [dynamicFrozenSet_rowMergeMatrix hR]
  exact Finset.card_image_of_injOn fun p hp q hq heq ↦ Prod.ext (hdisj p hp q hq heq) heq

theorem filter_rowMergeMatrix_eq_singleton (hR : ValidRowMerges I R)
    (hdisj : DisjointFrozenTargets R) {i d : Fin (2 ^ n)} (hid : (i, d) ∈ R) :
    (I.filter fun h ↦ rowMergeMatrix I R h d = 1) = {i} := by
  have hp := hR (i, d) hid
  ext h; simp only [Finset.mem_filter, rowMergeMatrix_apply, Finset.mem_singleton]
  constructor
  · rintro ⟨hhI, hval⟩
    have hne : h ≠ d := fun heq ↦ hp.2.1 (heq ▸ hhI)
    simp only [hhI, hne, and_false, false_or, ite_eq_left_iff, zero_ne_one, imp_false,
      not_not] at hval
    exact hdisj (h, d) hval (i, d) hid rfl
  · rintro rfl; exact ⟨hp.1, by simp [hid]⟩

@[simp] theorem dynamicFrozenXorCount_rowMergeMatrix_eq_zero
    (hdisj : DisjointFrozenTargets R) {f : Fin (2 ^ n)} (hf : f ∉ I) :
    dynamicFrozenXorCount I (rowMergeMatrix I R) f = 0 := by
  rw [dynamicFrozenXorCount_def]
  have hle : (I.filter fun h ↦ rowMergeMatrix I R h f = 1).card ≤ 1 := by
    rw [Finset.card_le_one_iff]; intro h₁ h₂ hh₁ hh₂
    simp only [Finset.mem_filter, rowMergeMatrix_apply] at hh₁ hh₂
    have hne₁ : h₁ ≠ f := fun heq ↦ hf (heq ▸ hh₁.1)
    have hne₂ : h₂ ≠ f := fun heq ↦ hf (heq ▸ hh₂.1)
    simp only [hh₁.1, hne₁, and_false, false_or, ite_eq_left_iff, zero_ne_one, imp_false,
      not_not] at hh₁
    simp only [hh₂.1, hne₂, and_false, false_or, ite_eq_left_iff, zero_ne_one, imp_false,
      not_not] at hh₂
    exact hdisj (h₁, f) hh₁.2 (h₂, f) hh₂.2 rfl
  omega

/-- Row-merged polar codes with disjoint frozen targets require $N_{\mathrm{XOR}} = 0$ binary XOR
precoding operations across all dynamic frozen bits. -/
@[simp] theorem totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero
    (hdisj : DisjointFrozenTargets R) :
    totalDynamicFrozenXorCount I (rowMergeMatrix I R) = 0 := by
  rw [totalDynamicFrozenXorCount_def]
  exact Finset.sum_eq_zero fun d hd ↦
    dynamicFrozenXorCount_rowMergeMatrix_eq_zero hdisj (mem_dynamicFrozenSet.mp hd).1

/-- **Row-Merged Repetition Law**: under `ValidRowMerges I R` and `DisjointFrozenTargets R`, for
every $(i, d) \in \mathcal{R}$ and message $m$, $u_d = u_i$. -/
theorem ptpcPreTransform_rowMergeMatrix_of_mem (hR : ValidRowMerges I R)
    (hdisj : DisjointFrozenTargets R) (m : I → ZMod 2) {i d : Fin (2 ^ n)}
    (hid : (i, d) ∈ R) :
    ptpcPreTransform I (rowMergeMatrix I R) m d =
      ptpcPreTransform I (rowMergeMatrix I R) m i := by
  have hp := hR (i, d) hid
  rw [ptpcPreTransform_apply_of_isSystematicPreTransform
      (isSystematicPreTransform_rowMergeMatrix hR) m hp.1,
    ptpcPreTransform_eq_submatrix_vecMul]
  simp only [vecMul, dotProduct, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single ⟨i, hp.1⟩]
  · simp [hid]
  · intro r _ hr_ne
    have hval_ne : r.1 ≠ i := fun h ↦ hr_ne (Subtype.ext h)
    have hrd_ne : r.1 ≠ d := fun h ↦ hp.2.1 (h ▸ r.2)
    have hnotR : (r.1, d) ∉ R := fun hrR ↦ hval_ne (hdisj (r.1, d) hrR (i, d) hid rfl)
    simp [rowMergeMatrix_apply, hrd_ne, hnotR]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem ptpcPreTransform_rowMergeMatrix_eq_rateProfileVec (hR : ValidRowMerges I R)
    (hdisj : DisjointFrozenTargets R) (m : I → ZMod 2) {i d : Fin (2 ^ n)}
    (hid : (i, d) ∈ R) :
    ptpcPreTransform I (rowMergeMatrix I R) m d = rateProfileVec I m i := by
  rw [ptpcPreTransform_rowMergeMatrix_of_mem hR hdisj m hid,
    ptpcPreTransform_apply_of_isSystematicPreTransform
      (isSystematicPreTransform_rowMergeMatrix hR) m (hR (i, d) hid).1,
    rateProfileVec_apply_mem I m (hR (i, d) hid).1]

end RowMergeProps

/-! ### Shared Section III-A Rate-Profile Index Sets -/

/-- Minimum polar row weight $w_{\min}(\mathcal{I}) = d_{\min}(\mathcal{P}(\mathcal{I}))$. -/
noncomputable def minRowWeight (n : ℕ) (I : Finset (Fin (2 ^ n))) : ℕ :=
  Set.hammingMinDist (polarCode n I : Set (Fin (2 ^ n) → ZMod 2))

theorem minRowWeight_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    minRowWeight n I = Set.hammingMinDist (polarCode n I : Set (Fin (2 ^ n) → ZMod 2)) := (rfl)

@[simp] theorem minRowWeight_empty (n : ℕ) : minRowWeight n ∅ = 0 := by
  rw [minRowWeight_def, polarCode_empty]
  exact Set.hammingMinDist_eq_zero_of_subsingleton fun x hx y hy ↦ by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; rw [hx, hy]

theorem minRowWeight_eq_inf' {n : ℕ} {I : Finset (Fin (2 ^ n))} (hI : I.Nonempty) :
    minRowWeight n I = I.inf' hI (fun i ↦ 2 ^ i.1.popcount) :=
  hammingMinDist_polarCode_eq_inf' hI

theorem minRowWeight_le_hammingNorm {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {i : Fin (2 ^ n)} (hi : i ∈ I) :
    minRowWeight n I ≤ hammingNorm (polarTransformRow n i) := by
  rw [minRowWeight_eq_inf' ⟨i, hi⟩, hammingNorm_polarTransformRow]; exact Finset.inf'_le _ hi

theorem minRowWeight_pos {n : ℕ} {I : Finset (Fin (2 ^ n))} (hI : I.Nonempty) :
    0 < minRowWeight n I := by
  rw [minRowWeight_eq_inf' hI]
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hI (fun i : Fin (2 ^ n) ↦ 2 ^ i.1.popcount)
  rw [hi_eq]; exact Nat.two_pow_pos _

/-- Subset of minimum-weight information indices
$\mathcal{I}_{w_{\min}} = \{j \in \mathcal{I} \mid \mathrm{wt}(g_j) = w_{\min}\}$. -/
noncomputable def minWeightIndices (n : ℕ) (I : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  I.filter fun j ↦ hammingNorm (polarTransformRow n j) = minRowWeight n I

theorem minWeightIndices_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    minWeightIndices n I =
      I.filter fun j ↦ hammingNorm (polarTransformRow n j) = minRowWeight n I := (rfl)
theorem minWeightIndices_subset (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    minWeightIndices n I ⊆ I := Finset.filter_subset _ _
@[simp] theorem minWeightIndices_empty (n : ℕ) : minWeightIndices n ∅ = ∅ := by
  ext j; simp [minWeightIndices]

/-- Subsequent frozen indices $\mathcal{F}_i^* = \{f \in \mathcal{F} \mid i < f \text{ and }
\mathrm{wt}(g_i \oplus g_f) > \mathrm{wt}(g_i)\}$. -/
def weightIncreasingFrozen (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    Finset (Fin (2 ^ n)) :=
  (frozenSet I).filter fun f ↦
    i < f ∧ hammingNorm (polarTransformRow n i) <
      hammingNorm (polarTransformRow n i + polarTransformRow n f)

theorem weightIncreasingFrozen_def (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    weightIncreasingFrozen n I i =
      (frozenSet I).filter fun f ↦
        i < f ∧ hammingNorm (polarTransformRow n i) <
          hammingNorm (polarTransformRow n i + polarTransformRow n f) := (rfl)

/-- Subsequent frozen indices $\mathcal{F}_i^\circ = \{f \in \mathcal{F} \mid i < f\} \setminus
\mathcal{F}_i^*$. -/
def weightNonIncreasingFrozen (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    Finset (Fin (2 ^ n)) :=
  ((frozenSet I).filter fun f ↦ i < f) \ weightIncreasingFrozen n I i

theorem weightNonIncreasingFrozen_def (n : ℕ) (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    weightNonIncreasingFrozen n I i =
      ((frozenSet I).filter fun f ↦ i < f) \ weightIncreasingFrozen n I i := (rfl)

/-- Pre-transformable minimum-weight coset indices $\mathcal{I}_{w_{\min}}^* =
\{i \in \mathcal{I}_{w_{\min}} \mid \mathcal{F}_i^* \neq \emptyset\}$. -/
noncomputable def preTransformableIndices (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Finset (Fin (2 ^ n)) :=
  (minWeightIndices n I).filter fun i ↦ (weightIncreasingFrozen n I i).Nonempty

theorem preTransformableIndices_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    preTransformableIndices n I =
      (minWeightIndices n I).filter fun i ↦ (weightIncreasingFrozen n I i).Nonempty := (rfl)
theorem preTransformableIndices_subset_minWeightIndices (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    preTransformableIndices n I ⊆ minWeightIndices n I := Finset.filter_subset _ _

/-- Non-pre-transformable minimum-weight coset indices $\mathcal{I}_{w_{\min}}^\circ =
\mathcal{I}_{w_{\min}} \setminus \mathcal{I}_{w_{\min}}^*$. -/
noncomputable def nonPreTransformableIndices (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    Finset (Fin (2 ^ n)) :=
  minWeightIndices n I \ preTransformableIndices n I

theorem nonPreTransformableIndices_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    nonPreTransformableIndices n I = minWeightIndices n I \ preTransformableIndices n I := (rfl)

theorem preTransformableIndices_union_nonPreTransformableIndices (n : ℕ)
    (I : Finset (Fin (2 ^ n))) :
    preTransformableIndices n I ∪ nonPreTransformableIndices n I = minWeightIndices n I :=
  Finset.union_sdiff_of_subset (preTransformableIndices_subset_minWeightIndices n I)

section IndexSetMemberships

variable {n : ℕ} {I : Finset (Fin (2 ^ n))}

theorem mem_minWeightIndices_iff_hammingNorm {j : Fin (2 ^ n)} :
    j ∈ minWeightIndices n I ↔
      j ∈ I ∧ hammingNorm (polarTransformRow n j) = minRowWeight n I := Finset.mem_filter

@[simp, grind =] theorem mem_minWeightIndices {j : Fin (2 ^ n)} :
    j ∈ minWeightIndices n I ↔ j ∈ I ∧ 2 ^ j.1.popcount = minRowWeight n I := by
  rw [mem_minWeightIndices_iff_hammingNorm, hammingNorm_polarTransformRow]

theorem minWeightIndices_eq_filter_inf' (hI : I.Nonempty) :
    minWeightIndices n I =
      I.filter fun j ↦ 2 ^ j.1.popcount = I.inf' hI (fun i ↦ 2 ^ i.1.popcount) := by
  ext j; simp [minRowWeight_eq_inf' hI]

theorem minWeightIndices_nonempty (hI : I.Nonempty) : (minWeightIndices n I).Nonempty := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hI (fun i : Fin (2 ^ n) ↦ 2 ^ i.1.popcount)
  exact ⟨j, mem_minWeightIndices.mpr ⟨hj, by rw [minRowWeight_eq_inf' hI, heq]⟩⟩

theorem mem_weightIncreasingFrozen_iff_hammingNorm {i f : Fin (2 ^ n)} :
    f ∈ weightIncreasingFrozen n I i ↔
      f ∉ I ∧ i < f ∧ hammingNorm (polarTransformRow n i) <
        hammingNorm (polarTransformRow n i + polarTransformRow n f) := by
  simp only [weightIncreasingFrozen, Finset.mem_filter, mem_frozenSet]

@[simp, grind =] theorem mem_weightIncreasingFrozen {i f : Fin (2 ^ n)} :
    f ∈ weightIncreasingFrozen n I i ↔
      f ∉ I ∧ i < f ∧ 2 ^ i.1.popcount <
        hammingNorm (polarTransformRow n i + polarTransformRow n f) := by
  rw [mem_weightIncreasingFrozen_iff_hammingNorm, hammingNorm_polarTransformRow]

private theorem nat_ldiff_eq_xor_and (a b : ℕ) : Nat.ldiff a b = a ^^^ (a &&& b) := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [Nat.testBit_ldiff, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> rfl

theorem mem_weightIncreasingFrozen_iff_ldiff {i f : Fin (2 ^ n)} :
    f ∈ weightIncreasingFrozen n I i ↔
      f ∉ I ∧ i < f ∧ 2 ≤ (Nat.ldiff f.1 i.1).popcount := by
  rw [mem_weightIncreasingFrozen_iff_hammingNorm, lt_hammingNorm_polarTransformRow_add_iff]

theorem mem_weightIncreasingFrozen_iff_xor_and {i f : Fin (2 ^ n)} :
    f ∈ weightIncreasingFrozen n I i ↔
      f ∉ I ∧ i < f ∧ 2 ≤ (f.1 ^^^ (f.1 &&& i.1)).popcount := by
  rw [mem_weightIncreasingFrozen_iff_ldiff, nat_ldiff_eq_xor_and]

@[simp, grind =] theorem mem_weightNonIncreasingFrozen {i f : Fin (2 ^ n)} :
    f ∈ weightNonIncreasingFrozen n I i ↔
      f ∉ I ∧ i < f ∧
        hammingNorm (polarTransformRow n i + polarTransformRow n f) ≤ 2 ^ i.1.popcount := by
  simp only [weightNonIncreasingFrozen, Finset.mem_sdiff, Finset.mem_filter, mem_frozenSet,
    mem_weightIncreasingFrozen, not_and, not_lt]; tauto

theorem mem_preTransformableIndices_iff {i : Fin (2 ^ n)} :
    i ∈ preTransformableIndices n I ↔
      i ∈ minWeightIndices n I ∧ (weightIncreasingFrozen n I i).Nonempty := Finset.mem_filter

@[simp, grind =] theorem mem_preTransformableIndices {i : Fin (2 ^ n)} :
    i ∈ preTransformableIndices n I ↔
      (i ∈ I ∧ 2 ^ i.1.popcount = minRowWeight n I) ∧
        (weightIncreasingFrozen n I i).Nonempty := by
  rw [mem_preTransformableIndices_iff, mem_minWeightIndices]

theorem mem_nonPreTransformableIndices_iff {i : Fin (2 ^ n)} :
    i ∈ nonPreTransformableIndices n I ↔
      i ∈ minWeightIndices n I ∧ weightIncreasingFrozen n I i = ∅ := by
  simp only [nonPreTransformableIndices_def, Finset.mem_sdiff, mem_preTransformableIndices_iff,
    not_and, Finset.not_nonempty_iff_eq_empty]
  tauto

@[simp, grind =] theorem mem_nonPreTransformableIndices {i : Fin (2 ^ n)} :
    i ∈ nonPreTransformableIndices n I ↔
      (i ∈ I ∧ 2 ^ i.1.popcount = minRowWeight n I) ∧ weightIncreasingFrozen n I i = ∅ := by
  rw [mem_nonPreTransformableIndices_iff, mem_minWeightIndices]

end IndexSetMemberships

theorem weightIncreasingFrozen_union_weightNonIncreasingFrozen (n : ℕ)
    (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    weightIncreasingFrozen n I i ∪ weightNonIncreasingFrozen n I i =
      (frozenSet I).filter fun f ↦ i < f := by
  ext f
  simp only [Finset.mem_union, mem_weightIncreasingFrozen, mem_weightNonIncreasingFrozen,
    Finset.mem_filter, mem_frozenSet]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hlt⟩ ↦ ?_⟩
  · rcases h with ⟨hf, hlt, _⟩ | ⟨hf, hlt, _⟩ <;> exact ⟨hf, hlt⟩
  · rcases lt_or_ge (2 ^ i.1.popcount)
        (hammingNorm (polarTransformRow n i + polarTransformRow n f)) with h | h
    · exact Or.inl ⟨hf, hlt, h⟩
    · exact Or.inr ⟨hf, hlt, h⟩

end Papers.arxiv_2312_14749
