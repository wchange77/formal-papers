module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Evgeny Belyaev, Peter
   Trifonov, "Distributed Video Coding Based on Polar Codes", arXiv:2301.07566 (v1),
   https://arxiv.org/abs/2301.07566v1, DOI: https://doi.org/10.1109/LCOMM.2023.3237285. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.Coding.PolarCode.Basic
public import Papers.arxiv_2301_07566.DvcFramework
public import Papers.arxiv_2301_07566.PolarSubchannel
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Tactic.FinCases

/-!
# Polar Codes, Channel Degradation, and Rate-Compatible Shortened Nested Polar Codes

Formalization of Section II-C and the algebraic, degradation, shortening,
and fast-transform foundations of Section IV of Grigorii Trofimiuk,
Evgeny Belyaev, and Peter Trifonov, *Distributed Video Coding Based on Polar Codes*
(`arXiv:2301.07566v1`), built on canonical `PaperLib` and `TauCeti` carriers under standard
Lean axioms.

## Main declarations

* **Section II-C & Lemma 1**: `polarCodeOfFrozen`,
  `mem_polarCodeOfFrozen_iff`, `mem_polarCodeOfFrozen_iff_vecMul`, `polarCodeOfFrozen_antitone`,
  `finrank_polarCodeOfFrozen`, `lemma_1_subchannel_degraded`, `lemma_1_bhattacharyya_ge`.
* **Section IV — Shortened Nested Polar Codes via `TauCeti.shorten`**:
  `shortenedPolarMatrix`, `shortenedPolarMatrix_mul_self`, `shortenedPrefixEquiv`,
  `shortenedPolarCode`, `extendByZeroToPowTwo`, `extendByZero_mem_polarCodeOfFrozen_iff`,
  `mem_shortenedPolarCode_iff`, `shortenedPolarCode_antitone`, `finrank_shortenedPolarCode`.
* **Section IV — Reliability Parity Checks & Explicit Submatrix Inverse**:
  `frozenSetOfReliability`, `shortenedPolarParityCheck`, `checkedBy_shortenedPolarParityCheck`,
  `isParityCheckMatrix_shortenedPolarParityCheck`, `shortenedPolarCode_reliability_mono`,
  `finrank_shortenedPolarCode_reliability`, `shortenedPolarInvTranspose`,
  `transpose_shortenedPolarParityCheck_zero_mul_inv`,
  `inv_transpose_shortenedPolarParityCheck_zero`, `recover_bitplane_from_full_syndrome`,
  `recoverBitplaneFromFullSyndrome_shortenedPolar`, `isUnit_det_shortenedPolarParityCheck_zero`,
  `linearIndependent_row_shortenedPolarParityCheck_zero`,
  `stageParityCheck_shortenedPolarParityCheck_zero`,
  `stageLinearCode_shortenedPolarParityCheck_zero`.
* **Section IV — Recursive Fast Butterfly Polar Transform**: `fastPolarTransformWithOps`,
  `fastPolarTransform`, `fastPolarTransformOps`, `fastPolarTransform_eq_vecMul`,
  `fastPolarTransformOps_eq`, `fastPolarTransformOps_le`, `permuteSyndromeForButterfly`,
  `fastPolarTransform_permuteSyndromeForButterfly`, `recover_bitplane_via_fastPolarTransform`.

## Source correspondence

* `background.tex` (Section II-C,
  lines 88–105): `polarCodeOfFrozen`, `mem_polarCodeOfFrozen_iff`, `finrank_polarCodeOfFrozen`.
* `polardvc.tex` (Section IV, Lemma 1 `\label{lBD}` lines 72–75;
  `\label{sNestedPolar}` lines 65–79, 101–103): `lemma_1_subchannel_degraded`,
  `lemma_1_bhattacharyya_ge`, `shortenedPolarMatrix`, `shortenedPolarCode`,
  `frozenSetOfReliability`, `shortenedPolarParityCheck`, `shortenedPolarInvTranspose`,
  `recover_bitplane_from_full_syndrome`, `fastPolarTransformWithOps`,
  `fastPolarTransform_eq_vecMul`, `fastPolarTransformOps_eq`,
  `recover_bitplane_via_fastPolarTransform`.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_07566

open scoped BigOperators ENNReal NNReal Matrix Kronecker
open Finset Function InformationTheory TauCeti

/-! ### Section II-C & Section IV Lemma 1: Frozen-Set Polar Codes and Channel Degradation -/

/-- The $(N = 2^m, k)$ binary polar code with frozen index set `F : Finset (Fin (2 ^ m))`,
defined via canonical `InformationTheory.polarCode` on the complementary information set `Fᶜ`. -/
def polarCodeOfFrozen (m : ℕ) (F : Finset (Fin (2 ^ m))) : LinearCode (ZMod 2) (Fin (2 ^ m)) :=
  polarCode m Fᶜ
/-- Definitional expansion of `polarCodeOfFrozen`. -/
theorem polarCodeOfFrozen_def (m : ℕ) (F : Finset (Fin (2 ^ m))) :
    polarCodeOfFrozen m F = polarCode m Fᶜ := by rfl
/-- Generator-form membership characterization for `polarCodeOfFrozen m F`. -/
@[simp, grind =] theorem mem_polarCodeOfFrozen_iff {m : ℕ} {F : Finset (Fin (2 ^ m))}
    {c : Fin (2 ^ m) → ZMod 2} : c ∈ polarCodeOfFrozen m F ↔
      ∃ u : Fin (2 ^ m) → ZMod 2, (∀ i ∈ F, u i = 0) ∧ u ᵥ* polarTransformMatrix m = c := by
  rw [polarCodeOfFrozen_def, mem_polarCode_iff_exists_vecMul]; simp
/-- Transform-domain membership characterization for `polarCodeOfFrozen m F`. -/
theorem mem_polarCodeOfFrozen_iff_vecMul {m : ℕ} {F : Finset (Fin (2 ^ m))}
    {c : Fin (2 ^ m) → ZMod 2} :
    c ∈ polarCodeOfFrozen m F ↔ ∀ i ∈ F, (c ᵥ* polarTransformMatrix m) i = 0 := by
  rw [mem_polarCodeOfFrozen_iff]
  refine ⟨?_, fun hc ↦ ⟨c ᵥ* polarTransformMatrix m, hc, vecMul_polarTransformMatrix_vecMul m c⟩⟩
  rintro ⟨u, hu, rfl⟩; rw [vecMul_polarTransformMatrix_vecMul]; exact hu
/-- Enlarging the frozen set `F` shrinks `polarCodeOfFrozen m F`. -/
theorem polarCodeOfFrozen_antitone (m : ℕ) {F₁ F₂ : Finset (Fin (2 ^ m))} (h : F₁ ⊆ F₂) :
    polarCodeOfFrozen m F₂ ≤ polarCodeOfFrozen m F₁ :=
  polarCode_mono (Finset.compl_subset_compl.mpr h)
/-- The $\mathbb{F}_2$-dimension of `polarCodeOfFrozen m F` equals `2 ^ m - F.card`. -/
@[simp] theorem finrank_polarCodeOfFrozen (m : ℕ) (F : Finset (Fin (2 ^ m))) :
    Module.finrank (ZMod 2) (polarCodeOfFrozen m F) = 2 ^ m - F.card := by
  rw [polarCodeOfFrozen_def, finrank_polarCode, Finset.card_compl, Fintype.card_fin]
/-- Paper Lemma 1 (`polardvc.tex`, part 1): stochastic degradation $W \preceq W'$
is preserved by every Arıkan synthetic bit subchannel, $W_m^{(i)} \preceq W_m'^{(i)}$. -/
theorem lemma_1_subchannel_degraded {Y Y' : Type*}
    {W : ZMod 2 → PMF Y} {W' : ZMod 2 → PMF Y'}
    (hdeg : IsChannelDegraded W W') (m : ℕ) (i : Fin (2 ^ m)) :
    IsChannelDegraded (polarSubchannel W m i) (polarSubchannel W' m i) :=
  polarSubchannel_degraded_of_degraded hdeg m i
/-- Paper Lemma 1 (`polardvc.tex`, part 2): stochastic degradation $W \preceq W'$
implies $Z(W_m'^{(i)}) \le Z(W_m^{(i)})$ for every synthetic bit subchannel. -/
theorem lemma_1_bhattacharyya_ge {Y Y' : Type*} [Fintype Y] [Fintype Y']
    {W : ZMod 2 → PMF Y} {W' : ZMod 2 → PMF Y'}
    (hdeg : IsChannelDegraded W W') (m : ℕ) (i : Fin (2 ^ m)) :
    polarSubchannelBhattacharyya W' m i ≤ polarSubchannelBhattacharyya W m i :=
  polarSubchannelBhattacharyya_ge_of_degraded hdeg m i

/-! ### Section IV: Shortened Nested Polar Codes via Canonical `TauCeti.shorten` -/

private lemma sum_fin_pow_two_eq_sum_castLE {t n : ℕ} (hn : n ≤ 2 ^ t)
    (f : Fin (2 ^ t) → ZMod 2) (hf : ∀ k : Fin (2 ^ t), n ≤ k.val → f k = 0) :
    ∑ k : Fin (2 ^ t), f k = ∑ k : Fin n, f (Fin.castLE hn k) := by
  have hmap : ∑ k : Fin n, f (Fin.castLE hn k) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb hn), f k :=
    (Finset.sum_map Finset.univ (Fin.castLEEmb hn) f).symm
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hf k ?_).symm
  by_contra hlt; push Not at hlt
  exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)

/-- The leading $n \times n$ principal submatrix of `InformationTheory.polarTransformMatrix t`
for any block length $n \le 2^t$. -/
def shortenedPolarMatrix (t n : ℕ) (hn : n ≤ 2 ^ t) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (polarTransformMatrix t).submatrix (Fin.castLE hn) (Fin.castLE hn)
/-- Definitional expansion of `shortenedPolarMatrix`. -/
theorem shortenedPolarMatrix_def (t n : ℕ) (hn : n ≤ 2 ^ t) :
    shortenedPolarMatrix t n hn =
      (polarTransformMatrix t).submatrix (Fin.castLE hn) (Fin.castLE hn) := by rfl
/-- Entrywise evaluation of `shortenedPolarMatrix t n hn`. -/
@[simp, grind =] theorem shortenedPolarMatrix_apply (t n : ℕ) (hn : n ≤ 2 ^ t) (i j : Fin n) :
    shortenedPolarMatrix t n hn i j =
      polarTransformMatrix t (Fin.castLE hn i) (Fin.castLE hn j) := by rfl
/-- Every diagonal entry of `shortenedPolarMatrix t n hn` equals `1`. -/
theorem shortenedPolarMatrix_self (t n : ℕ) (hn : n ≤ 2 ^ t) (i : Fin n) :
    shortenedPolarMatrix t n hn i i = 1 :=
  polarTransformMatrix_diag t (Fin.castLE hn i)
/-- `shortenedPolarMatrix t n hn` is lower-triangular: entry `(i, j)` vanishes for `i < j`. -/
theorem shortenedPolarMatrix_eq_zero_of_lt {t n : ℕ} {hn : n ≤ 2 ^ t} {i j : Fin n}
    (h : i < j) : shortenedPolarMatrix t n hn i j = 0 :=
  polarTransformMatrix_isLowerTriangular t h
/-- Because `InformationTheory.polarTransformMatrix t` is lower-triangular and involutive, its
leading $n \times n$ principal submatrix `shortenedPolarMatrix t n hn` is involutive. -/
@[simp, grind =] theorem shortenedPolarMatrix_mul_self (t n : ℕ) (hn : n ≤ 2 ^ t) :
    shortenedPolarMatrix t n hn * shortenedPolarMatrix t n hn = 1 := by
  ext i j
  have hfull : (polarTransformMatrix t * polarTransformMatrix t)
      (Fin.castLE hn i) (Fin.castLE hn j) =
      (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (Fin.castLE hn i) (Fin.castLE hn j) := by
    rw [polarTransformMatrix_mul_self]
  rw [Matrix.mul_apply, sum_fin_pow_two_eq_sum_castLE hn] at hfull
  · rw [Matrix.mul_apply]
    have hEq :
        (∑ k : Fin n, shortenedPolarMatrix t n hn i k * shortenedPolarMatrix t n hn k j) =
        ∑ k : Fin n, polarTransformMatrix t (Fin.castLE hn i) (Fin.castLE hn k) *
          polarTransformMatrix t (Fin.castLE hn k) (Fin.castLE hn j) := rfl
    rw [hEq, hfull]; simp [Matrix.one_apply, Fin.ext_iff]
  · intro k hk
    have hik : Fin.castLE hn i < k := Fin.lt_def.mpr (Nat.lt_of_lt_of_le i.isLt hk)
    have hzero : polarTransformMatrix t (Fin.castLE hn i) k = 0 :=
      polarTransformMatrix_isLowerTriangular t hik
    rw [hzero, zero_mul]
/-- Vector-matrix multiplication by `shortenedPolarMatrix t n hn` is an involution. -/
theorem vecMul_shortenedPolarMatrix_vecMul (t n : ℕ) (hn : n ≤ 2 ^ t) (u : Fin n → ZMod 2) :
    (u ᵥ* shortenedPolarMatrix t n hn) ᵥ* shortenedPolarMatrix t n hn = u := by
  rw [Matrix.vecMul_vecMul, shortenedPolarMatrix_mul_self, Matrix.vecMul_one]

/-- Canonical equivalence between `{ j : Fin (2 ^ t) // j.val < n }` and `Fin n`. -/
def shortenedPrefixEquiv {t n : ℕ} (hn : n ≤ 2 ^ t) :
    { j : Fin (2 ^ t) // j.val < n } ≃ Fin n where
  toFun j := ⟨j.1.val, j.2⟩
  invFun i := ⟨Fin.castLE hn i, i.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
/-- Evaluation of `shortenedPrefixEquiv`. -/
@[simp, grind =]
theorem shortenedPrefixEquiv_apply {t n : ℕ} (hn : n ≤ 2 ^ t)
    (j : { j : Fin (2 ^ t) // j.val < n }) :
    shortenedPrefixEquiv hn j = ⟨j.1.val, j.2⟩ := by rfl
/-- Evaluation of `(shortenedPrefixEquiv hn).symm`. -/
@[simp, grind =]
theorem shortenedPrefixEquiv_symm_apply {t n : ℕ} (hn : n ≤ 2 ^ t) (i : Fin n) :
    (shortenedPrefixEquiv hn).symm i = ⟨Fin.castLE hn i, i.isLt⟩ := by rfl

/-- The shortened polar code of length $n \le 2^t$ with in-range frozen set `F : Finset (Fin n)`,
defined directly via canonical `TauCeti.shorten` on `{ j | j.val < n }` and `TauCeti.reindex`. -/
def shortenedPolarCode (t n : ℕ) (hn : n ≤ 2 ^ t) (F : Finset (Fin n)) :
    LinearCode (ZMod 2) (Fin n) :=
  TauCeti.reindex
    (TauCeti.shorten (polarCodeOfFrozen t (F.map (Fin.castLEEmb hn)))
      { j : Fin (2 ^ t) | j.val < n })
    (shortenedPrefixEquiv hn).symm
/-- Definitional expansion of `shortenedPolarCode`. -/
theorem shortenedPolarCode_def (t n : ℕ) (hn : n ≤ 2 ^ t) (F : Finset (Fin n)) :
    shortenedPolarCode t n hn F =
      TauCeti.reindex
        (TauCeti.shorten (polarCodeOfFrozen t (F.map (Fin.castLEEmb hn)))
          { j : Fin (2 ^ t) | j.val < n })
        (shortenedPrefixEquiv hn).symm := by rfl

/-- Extend a length-$n$ word `v : Fin n → ZMod 2` by zero at the last $2^t - n$ coordinates. -/
def extendByZeroToPowTwo {t n : ℕ} (_hn : n ≤ 2 ^ t) (v : Fin n → ZMod 2)
    (j : Fin (2 ^ t)) : ZMod 2 :=
  if h : j.val < n then v ⟨j.val, h⟩ else 0
/-- Definitional expansion of `extendByZeroToPowTwo`. -/
theorem extendByZeroToPowTwo_def {t n : ℕ} (hn : n ≤ 2 ^ t) (v : Fin n → ZMod 2)
    (j : Fin (2 ^ t)) :
    extendByZeroToPowTwo hn v j = if h : j.val < n then v ⟨j.val, h⟩ else 0 := by rfl
/-- Evaluating `extendByZeroToPowTwo` on `Fin.castLE hn i` gives `v i`. -/
@[simp, grind =]
theorem extendByZeroToPowTwo_castLE {t n : ℕ} (hn : n ≤ 2 ^ t) (v : Fin n → ZMod 2) (i : Fin n) :
    extendByZeroToPowTwo hn v (Fin.castLE hn i) = v i := by
  simp [extendByZeroToPowTwo_def]
/-- Evaluating `extendByZeroToPowTwo` at `j` with `n ≤ j.val` gives `0`. -/
theorem extendByZeroToPowTwo_of_ge {t n : ℕ} (hn : n ≤ 2 ^ t) (v : Fin n → ZMod 2)
    {j : Fin (2 ^ t)} (hj : n ≤ j.val) : extendByZeroToPowTwo hn v j = 0 := by
  simp [extendByZeroToPowTwo_def, not_lt.mpr hj]

/-- Multiplying a zero-extended vector `extendByZeroToPowTwo hn v` by
`InformationTheory.polarTransformMatrix t` equals the zero-extension of
`v ᵥ* shortenedPolarMatrix t n hn`. -/
theorem extendByZeroToPowTwo_vecMul_polarTransformMatrix {t n : ℕ} (hn : n ≤ 2 ^ t)
    (v : Fin n → ZMod 2) :
    extendByZeroToPowTwo hn v ᵥ* polarTransformMatrix t =
      extendByZeroToPowTwo hn (v ᵥ* shortenedPolarMatrix t n hn) := by
  ext j
  by_cases hj : j.val < n
  · simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      extendByZeroToPowTwo_def, hj, ↓reduceDIte]
    rw [sum_fin_pow_two_eq_sum_castLE hn _ fun k hk ↦ by simp [not_lt.mpr hk]]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [shortenedPolarMatrix_apply]
  · have hge : n ≤ j.val := not_lt.mp hj
    rw [extendByZeroToPowTwo_of_ge hn _ hge]
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val < n
    · have hkj : k < j := Fin.lt_def.mpr (Nat.lt_of_lt_of_le hk hge)
      have hzero : polarTransformMatrix t k j = 0 := polarTransformMatrix_isLowerTriangular t hkj
      rw [hzero, mul_zero]
    · rw [extendByZeroToPowTwo_of_ge hn v (not_lt.mp hk), zero_mul]

/-- A word `c : Fin n → ZMod 2` belongs to `shortenedPolarCode t n hn F` iff its zero-extension to
length $2^t$ belongs to `polarCodeOfFrozen t (F.map (Fin.castLEEmb hn))`. -/
theorem extendByZero_mem_polarCodeOfFrozen_iff {t n : ℕ} (hn : n ≤ 2 ^ t) (F : Finset (Fin n))
    (c : Fin n → ZMod 2) :
    extendByZeroToPowTwo hn c ∈ polarCodeOfFrozen t (F.map (Fin.castLEEmb hn)) ↔
      c ∈ shortenedPolarCode t n hn F := by
  rw [shortenedPolarCode_def, TauCeti.mem_reindex]
  constructor
  · intro hc
    refine ⟨fun j ↦ c ⟨j.1.val, j.2⟩, ?_, fun _ ↦ rfl⟩
    rw [TauCeti.mem_shorten]
    refine ⟨extendByZeroToPowTwo hn c, hc,
      fun j hj ↦ extendByZeroToPowTwo_of_ge hn c (not_lt.mp hj), fun j ↦ ?_⟩
    have hj : j.1.val < n := j.2
    simp [extendByZeroToPowTwo_def, hj]
  · rintro ⟨x, hx, hxc⟩
    rw [TauCeti.mem_shorten] at hx
    rcases hx with ⟨w, hw, hw0, hwx⟩
    have hEq : extendByZeroToPowTwo hn c = w := by
      ext j
      by_cases hj : j.val < n
      · simp only [extendByZeroToPowTwo_def, hj, ↓reduceDIte]
        rw [← hxc ⟨j.val, hj⟩, shortenedPrefixEquiv_symm_apply]
        exact (hwx ⟨j, hj⟩).symm
      · rw [extendByZeroToPowTwo_of_ge hn c (not_lt.mp hj), hw0 j hj]
    rwa [hEq]

/-- Transform-domain membership characterization for `shortenedPolarCode t n hn F`. -/
theorem mem_shortenedPolarCode_iff_vecMul {t n : ℕ} {hn : n ≤ 2 ^ t} {F : Finset (Fin n)}
    {c : Fin n → ZMod 2} :
    c ∈ shortenedPolarCode t n hn F ↔ ∀ i ∈ F, (c ᵥ* shortenedPolarMatrix t n hn) i = 0 := by
  rw [← extendByZero_mem_polarCodeOfFrozen_iff, mem_polarCodeOfFrozen_iff_vecMul,
    extendByZeroToPowTwo_vecMul_polarTransformMatrix]
  simp [Finset.mem_map]

/-- Generator-form membership characterization for `shortenedPolarCode t n hn F`. -/
@[simp, grind =]
theorem mem_shortenedPolarCode_iff {t n : ℕ} {hn : n ≤ 2 ^ t} {F : Finset (Fin n)}
    {c : Fin n → ZMod 2} :
    c ∈ shortenedPolarCode t n hn F ↔
      ∃ u : Fin n → ZMod 2, (∀ i ∈ F, u i = 0) ∧ u ᵥ* shortenedPolarMatrix t n hn = c := by
  rw [mem_shortenedPolarCode_iff_vecMul]
  refine ⟨fun hc ↦ ⟨c ᵥ* shortenedPolarMatrix t n hn, hc,
      vecMul_shortenedPolarMatrix_vecMul t n hn c⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩; rw [vecMul_shortenedPolarMatrix_vecMul]; exact hu

/-- `shortenedPolarCode` is antitone with respect to the frozen set `F`. -/
theorem shortenedPolarCode_antitone (t n : ℕ) (hn : n ≤ 2 ^ t) {F₁ F₂ : Finset (Fin n)}
    (h : F₁ ⊆ F₂) : shortenedPolarCode t n hn F₂ ≤ shortenedPolarCode t n hn F₁ :=
  TauCeti.reindex_mono
    (TauCeti.shorten_mono (polarCodeOfFrozen_antitone t (Finset.map_subset_map.mpr h)) _) _

private def shortenedPolarCodeEquiv (t n : ℕ) (hn : n ≤ 2 ^ t) (F : Finset (Fin n)) :
    shortenedPolarCode t n hn F ≃ₗ[ZMod 2] ({ i : Fin n // i ∉ F } → ZMod 2) where
  toFun c i := (c.1 ᵥ* shortenedPolarMatrix t n hn) i.1
  map_add' _ _ := by ext; simp [Matrix.add_vecMul]
  map_smul' _ _ := by ext; simp [Matrix.smul_vecMul]
  invFun v :=
    ⟨(fun i ↦ if hi : i ∈ F then 0 else v ⟨i, hi⟩) ᵥ* shortenedPolarMatrix t n hn,
      mem_shortenedPolarCode_iff.mpr
        ⟨fun i ↦ if hi : i ∈ F then 0 else v ⟨i, hi⟩, fun _ hi ↦ by simp [hi], rfl⟩⟩
  left_inv c := by
    ext j
    have hmem := mem_shortenedPolarCode_iff_vecMul.mp c.2
    have hfun : (fun i ↦ if hi : i ∈ F then (0 : ZMod 2) else
        (c.1 ᵥ* shortenedPolarMatrix t n hn) i) = c.1 ᵥ* shortenedPolarMatrix t n hn := by
      ext i; by_cases hi : i ∈ F <;> simp [hi, hmem]
    change (((fun i ↦ if hi : i ∈ F then (0 : ZMod 2) else
        (c.1 ᵥ* shortenedPolarMatrix t n hn) i) ᵥ* shortenedPolarMatrix t n hn) j) = c.1 j
    rw [hfun, vecMul_shortenedPolarMatrix_vecMul]
  right_inv v := by
    ext ⟨i, hi⟩
    change (((fun k ↦ if hk : k ∈ F then 0 else v ⟨k, hk⟩) ᵥ* shortenedPolarMatrix t n hn) ᵥ*
      shortenedPolarMatrix t n hn) i = v ⟨i, hi⟩
    rw [vecMul_shortenedPolarMatrix_vecMul]; simp [hi]

/-- The $\mathbb{F}_2$-dimension of `shortenedPolarCode t n hn F` equals `n - F.card`. -/
@[simp]
theorem finrank_shortenedPolarCode (t n : ℕ) (hn : n ≤ 2 ^ t) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (shortenedPolarCode t n hn F) = n - F.card := by
  rw [(shortenedPolarCodeEquiv t n hn F).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-! ### Section IV: Reliability Sequences, Parity-Check Matrices, and Submatrix Inversion -/

/-- The frozen set $\{\mathcal{R}_0, \dots, \mathcal{R}_{n - k - 1}\}$ associated with a
reliability sequence `R : Fin n → Fin n` and target code dimension `k`. -/
def frozenSetOfReliability {n : ℕ} (R : Fin n → Fin n) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun r : Fin n ↦ r.val < n - k)).image R
/-- Definitional expansion of `frozenSetOfReliability`. -/
theorem frozenSetOfReliability_def {n : ℕ} (R : Fin n → Fin n) (k : ℕ) :
    frozenSetOfReliability R k = (Finset.univ.filter (fun r : Fin n ↦ r.val < n - k)).image R := by
  rfl
/-- Membership characterization for `frozenSetOfReliability R k`. -/
@[simp, grind =]
theorem mem_frozenSetOfReliability_iff {n : ℕ} {R : Fin n → Fin n} {k : ℕ} {i : Fin n} :
    i ∈ frozenSetOfReliability R k ↔ ∃ r : Fin n, r.val < n - k ∧ R r = i := by
  simp [frozenSetOfReliability_def]
/-- Increasing the dimension `k` shrinks `frozenSetOfReliability R k`. -/
theorem frozenSetOfReliability_antitone {n : ℕ} (R : Fin n → Fin n) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : frozenSetOfReliability R k₂ ⊆ frozenSetOfReliability R k₁ := by
  intro i hi; rw [mem_frozenSetOfReliability_iff] at hi ⊢
  rcases hi with ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩
/-- When `R` is injective, `(frozenSetOfReliability R k).card = n - k`. -/
@[simp, grind =]
theorem card_frozenSetOfReliability {n : ℕ} {R : Fin n → Fin n}
    (hR : Function.Injective R) (k : ℕ) : (frozenSetOfReliability R k).card = n - k := by
  rw [frozenSetOfReliability_def, Finset.card_image_of_injective _ hR]
  have hmap : Finset.univ.filter (fun r : Fin n ↦ r.val < n - k) =
      Finset.univ.map (Fin.castLEEmb (Nat.sub_le n k)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨⟨_, hm⟩, h⟩ ↦ h ▸ hm⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
/-- At dimension `k = n`, the frozen set is empty. -/
@[simp, grind =]
theorem frozenSetOfReliability_self {n : ℕ} (R : Fin n → Fin n) :
    frozenSetOfReliability R n = ∅ := by
  ext i; simp [mem_frozenSetOfReliability_iff]

/-- The $(n - k) \times n$ parity-check matrix $H_i$ of the $(n, k)$ shortened nested polar code:
row `r : Fin (n - k)` is the $\mathcal{R}_r$-th column of `shortenedPolarMatrix t n hn`. -/
def shortenedPolarParityCheck (t n : ℕ) (hn : n ≤ 2 ^ t) (R : Fin n → Fin n) (k : ℕ) :
    Matrix (Fin (n - k)) (Fin n) (ZMod 2) :=
  fun r j ↦ shortenedPolarMatrix t n hn j
    (R ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n k)⟩)
/-- Definitional expansion of `shortenedPolarParityCheck`. -/
theorem shortenedPolarParityCheck_def (t n : ℕ) (hn : n ≤ 2 ^ t) (R : Fin n → Fin n) (k : ℕ) :
    shortenedPolarParityCheck t n hn R k =
      fun (r : Fin (n - k)) (j : Fin n) ↦ shortenedPolarMatrix t n hn j
        (R ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n k)⟩) := by rfl
/-- Pointwise evaluation of `shortenedPolarParityCheck t n hn R k` at `(r, j)`. -/
@[simp, grind =]
theorem shortenedPolarParityCheck_apply (t n : ℕ) (hn : n ≤ 2 ^ t)
    (R : Fin n → Fin n) (k : ℕ) (r : Fin (n - k)) (j : Fin n) :
    shortenedPolarParityCheck t n hn R k r j =
      polarTransformMatrix t (Fin.castLE hn j)
        (Fin.castLE hn (R ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n k)⟩)) := by rfl

/-- The code checked by `shortenedPolarParityCheck t n hn R k` equals
`shortenedPolarCode t n hn (frozenSetOfReliability R k)`. -/
theorem checkedBy_shortenedPolarParityCheck (t n : ℕ) (hn : n ≤ 2 ^ t)
    (R : Fin n → Fin n) (k : ℕ) :
    (shortenedPolarParityCheck t n hn R k).checkedBy =
      shortenedPolarCode t n hn (frozenSetOfReliability R k) := by
  ext c
  rw [Matrix.mem_checkedBy_iff, mem_shortenedPolarCode_iff_vecMul, funext_iff]
  simp only [Matrix.mulVec, dotProduct, shortenedPolarParityCheck_apply, Pi.zero_apply,
    Matrix.vecMul_apply, mem_frozenSetOfReliability_iff, forall_exists_index, and_imp]
  constructor
  · intro h i r hr hRr; subst hRr; simpa [mul_comm] using h ⟨r.val, hr⟩
  · intro h r
    have hr := h (R ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n k)⟩)
      ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n k)⟩ r.isLt rfl
    simpa [mul_comm] using hr

/-- `shortenedPolarParityCheck t n hn R k` is a parity-check matrix for
`shortenedPolarCode t n hn (frozenSetOfReliability R k)`. -/
theorem isParityCheckMatrix_shortenedPolarParityCheck (t n : ℕ) (hn : n ≤ 2 ^ t)
    (R : Fin n → Fin n) (k : ℕ) :
    (shortenedPolarCode t n hn (frozenSetOfReliability R k)).IsParityCheckMatrix
      (shortenedPolarParityCheck t n hn R k) := by
  rw [LinearCode.isParityCheckMatrix_def]
  exact checkedBy_shortenedPolarParityCheck t n hn R k

/-- The shortened polar codes indexed by `frozenSetOfReliability R k` form a nested chain. -/
theorem shortenedPolarCode_reliability_mono (t n : ℕ) (hn : n ≤ 2 ^ t) (R : Fin n → Fin n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    shortenedPolarCode t n hn (frozenSetOfReliability R k₁) ≤
      shortenedPolarCode t n hn (frozenSetOfReliability R k₂) :=
  shortenedPolarCode_antitone t n hn (frozenSetOfReliability_antitone R hk)

/-- When `R` is injective and `k ≤ n`, the reliability-ordered shortened polar code has
$\mathbb{F}_2$-dimension `k`. -/
theorem finrank_shortenedPolarCode_reliability (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Injective R) {k : ℕ} (hk : k ≤ n) :
    Module.finrank (ZMod 2) (shortenedPolarCode t n hn (frozenSetOfReliability R k)) = k := by
  rw [finrank_shortenedPolarCode, card_frozenSetOfReliability hR k]; omega

/-- Explicit inverse $(\mathcal{H}_{\omega-1}^\top)^{-1}$ of
`(shortenedPolarParityCheck t n hn R 0)ᵀ`, defined directly as an $n \times n$ submatrix of
`InformationTheory.polarTransformMatrix t`. -/
def shortenedPolarInvTranspose (t n : ℕ) (hn : n ≤ 2 ^ t) (R : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  (polarTransformMatrix t).submatrix (fun r ↦ Fin.castLE hn (R r)) (Fin.castLE hn)
/-- Definitional expansion of `shortenedPolarInvTranspose`. -/
theorem shortenedPolarInvTranspose_def (t n : ℕ) (hn : n ≤ 2 ^ t) (R : Fin n → Fin n) :
    shortenedPolarInvTranspose t n hn R =
      (polarTransformMatrix t).submatrix (fun r ↦ Fin.castLE hn (R r)) (Fin.castLE hn) := by rfl
/-- Pointwise evaluation of `shortenedPolarInvTranspose t n hn R` at `(r, j)`. -/
@[simp, grind =]
theorem shortenedPolarInvTranspose_apply (t n : ℕ) (hn : n ≤ 2 ^ t)
    (R : Fin n → Fin n) (r j : Fin n) :
    shortenedPolarInvTranspose t n hn R r j =
      polarTransformMatrix t (Fin.castLE hn (R r)) (Fin.castLE hn j) := by rfl

/-- For bijective `R`, `shortenedPolarInvTranspose t n hn R` is a right inverse of
`(shortenedPolarParityCheck t n hn R 0)ᵀ`. -/
@[simp, grind =]
theorem transpose_shortenedPolarParityCheck_zero_mul_inv (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) :
    (shortenedPolarParityCheck t n hn R 0)ᵀ * shortenedPolarInvTranspose t n hn R = 1 := by
  ext i j
  have h1 :
      ((shortenedPolarParityCheck t n hn R 0)ᵀ * shortenedPolarInvTranspose t n hn R) i j =
        ∑ r : Fin n, shortenedPolarMatrix t n hn i (R r) * shortenedPolarMatrix t n hn (R r) j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [shortenedPolarMatrix_apply]
  have h2 :
      (∑ r : Fin n, shortenedPolarMatrix t n hn i (R r) * shortenedPolarMatrix t n hn (R r) j) =
        ∑ k : Fin n, shortenedPolarMatrix t n hn i k * shortenedPolarMatrix t n hn k j :=
    (Equiv.ofBijective R hR).sum_comp
      (fun k ↦ shortenedPolarMatrix t n hn i k * shortenedPolarMatrix t n hn k j)
  have h3 : (∑ k : Fin n, shortenedPolarMatrix t n hn i k * shortenedPolarMatrix t n hn k j) =
      (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
    rw [← Matrix.mul_apply, shortenedPolarMatrix_mul_self]
  exact h1.trans (h2.trans h3)

/-- For injective `R`, `shortenedPolarInvTranspose t n hn R` is a left inverse of
`(shortenedPolarParityCheck t n hn R 0)ᵀ`. -/
@[simp, grind =]
theorem shortenedPolarInvTranspose_mul_transpose_zero (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Injective R) :
    shortenedPolarInvTranspose t n hn R * (shortenedPolarParityCheck t n hn R 0)ᵀ = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply]
  have hmul :
      (∑ k : Fin n,
        shortenedPolarInvTranspose t n hn R r₁ k * (shortenedPolarParityCheck t n hn R 0)ᵀ k r₂) =
      (shortenedPolarMatrix t n hn * shortenedPolarMatrix t n hn) (R r₁) (R r₂) := by
    rw [Matrix.mul_apply]; rfl
  rw [hmul, shortenedPolarMatrix_mul_self]; simp [Matrix.one_apply, hR.eq_iff]

/-- `((shortenedPolarParityCheck t n hn R 0)ᵀ)⁻¹` coincides with the explicit submatrix
`shortenedPolarInvTranspose t n hn R` of `InformationTheory.polarTransformMatrix t`. -/
theorem inv_transpose_shortenedPolarParityCheck_zero (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) :
    ((shortenedPolarParityCheck t n hn R 0)ᵀ)⁻¹ = shortenedPolarInvTranspose t n hn R :=
  Matrix.inv_eq_right_inv (transpose_shortenedPolarParityCheck_zero_mul_inv t n hn hR)

/-- Exact bitplane recovery from the full syndrome (`background.tex`, line 78; `polardvc.tex`,
lines 101–102). -/
theorem recover_bitplane_from_full_syndrome (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) (b : Fin n → ZMod 2) :
    (b ᵥ* (shortenedPolarParityCheck t n hn R 0)ᵀ) ᵥ* shortenedPolarInvTranspose t n hn R = b := by
  rw [Matrix.vecMul_vecMul, transpose_shortenedPolarParityCheck_zero_mul_inv t n hn hR,
    Matrix.vecMul_one]
/-- Compatibility with `DvcFramework.recoverBitplaneFromFullSyndrome` and
`DvcFramework.fullSyndrome` for the shortened polar parity-check matrix at $k = 0$. -/
theorem recoverBitplaneFromFullSyndrome_shortenedPolar (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) (b : Fin n → ZMod 2) :
    recoverBitplaneFromFullSyndrome (shortenedPolarParityCheck t n hn R 0)
      (fullSyndrome (shortenedPolarParityCheck t n hn R 0) b) = b := by
  rw [recoverBitplaneFromFullSyndrome_def, fullSyndrome_def,
    inv_transpose_shortenedPolarParityCheck_zero t n hn hR]
  exact recover_bitplane_from_full_syndrome t n hn hR b
/-- For bijective `R`, `shortenedPolarParityCheck t n hn R 0` has unit determinant over
$\mathbb{F}_2$, discharging the invertibility hypothesis of
`DvcFramework.recoverBitplaneFromFullSyndrome_fullSyndrome`. -/
theorem isUnit_det_shortenedPolarParityCheck_zero (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) :
    IsUnit (shortenedPolarParityCheck t n hn R 0).det := by
  rw [← Matrix.det_transpose]
  exact Matrix.isUnit_det_of_right_inverse
    (transpose_shortenedPolarParityCheck_zero_mul_inv t n hn hR)
/-- For bijective `R`, the rows of `shortenedPolarParityCheck t n hn R 0` are linearly
independent over $\mathbb{F}_2$, discharging the row-independence hypothesis of
`DvcFramework.finrank_stageLinearCode`. -/
theorem linearIndependent_row_shortenedPolarParityCheck_zero (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) :
    LinearIndependent (ZMod 2) (shortenedPolarParityCheck t n hn R 0).row :=
  Matrix.linearIndependent_rows_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_shortenedPolarParityCheck_zero t n hn hR))
/-- Selecting the first $n - k_i$ rows of `shortenedPolarParityCheck t n hn R 0` via
`DvcFramework.stageParityCheck` equals `shortenedPolarParityCheck t n hn R (k i)`. -/
theorem stageParityCheck_shortenedPolarParityCheck_zero (t n ω : ℕ) (hn : n ≤ 2 ^ t)
    (R : Fin n → Fin n) (k : Fin ω → ℕ) (hk : ∀ i, k i ≤ n) (i : Fin ω) :
    stageParityCheck (shortenedPolarParityCheck t n hn R 0) k hk i =
      shortenedPolarParityCheck t n hn R (k i) := by
  ext r j; rw [stageParityCheck_apply]; rfl
/-- The stage-$i$ linear code `DvcFramework.stageLinearCode` built from
`shortenedPolarParityCheck t n hn R 0` equals
`shortenedPolarCode t n hn (frozenSetOfReliability R (k i))`. -/
theorem stageLinearCode_shortenedPolarParityCheck_zero (t n ω : ℕ) (hn : n ≤ 2 ^ t)
    (R : Fin n → Fin n) (k : Fin ω → ℕ) (hk : ∀ i, k i ≤ n) (i : Fin ω) :
    stageLinearCode (shortenedPolarParityCheck t n hn R 0) k hk i =
      shortenedPolarCode t n hn (frozenSetOfReliability R (k i)) := by
  rw [stageLinearCode_def, stageParityCheck_shortenedPolarParityCheck_zero,
    checkedBy_shortenedPolarParityCheck]

/-! ### Section IV: Recursive Fast Butterfly Polar Transform and Bitplane Recovery -/

/-- Recursive fast butterfly polar transform over $\mathbb{F}_2$, returning both the transformed
vector of length $2^t$ and the exact number of $\mathbb{F}_2$ additions performed. -/
def fastPolarTransformWithOps :
    (t : ℕ) → (Fin (2 ^ t) → ZMod 2) → (Fin (2 ^ t) → ZMod 2) × ℕ
  | 0, u => (u, 0)
  | t + 1, u =>
    let uEven : Fin (2 ^ t) → ZMod 2 := fun a ↦ u (finProdTwoEquiv t (a, 0))
    let uOdd : Fin (2 ^ t) → ZMod 2 := fun a ↦ u (finProdTwoEquiv t (a, 1))
    let uSum : Fin (2 ^ t) → ZMod 2 := fun a ↦ uEven a + uOdd a
    let resEven := fastPolarTransformWithOps t uSum
    let resOdd := fastPolarTransformWithOps t uOdd
    let out : Fin (2 ^ (t + 1)) → ZMod 2 := fun j ↦
      let p := (finProdTwoEquiv t).symm j
      if p.2 = 0 then resEven.1 p.1 else resOdd.1 p.1
    (out, resEven.2 + resOdd.2 + 2 ^ t)
/-- Base case of `fastPolarTransformWithOps` at `t = 0`. -/
@[simp] theorem fastPolarTransformWithOps_zero (u : Fin (2 ^ 0) → ZMod 2) :
    fastPolarTransformWithOps 0 u = (u, 0) := by rfl
/-- Recursive step of `fastPolarTransformWithOps` at `t + 1`. -/
theorem fastPolarTransformWithOps_succ (t : ℕ) (u : Fin (2 ^ (t + 1)) → ZMod 2) :
    fastPolarTransformWithOps (t + 1) u =
      let resEven := fastPolarTransformWithOps t
        (fun a ↦ u (finProdTwoEquiv t (a, 0)) + u (finProdTwoEquiv t (a, 1)))
      let resOdd := fastPolarTransformWithOps t (fun a ↦ u (finProdTwoEquiv t (a, 1)))
      (fun j ↦ let p := (finProdTwoEquiv t).symm j
        if p.2 = 0 then resEven.1 p.1 else resOdd.1 p.1,
       resEven.2 + resOdd.2 + 2 ^ t) := by rfl
/-- Output vector computed by the recursive fast butterfly polar transform. -/
def fastPolarTransform (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) : Fin (2 ^ t) → ZMod 2 :=
  (fastPolarTransformWithOps t u).1
/-- Definitional expansion of `fastPolarTransform`. -/
theorem fastPolarTransform_def (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) :
    fastPolarTransform t u = (fastPolarTransformWithOps t u).1 := by rfl
/-- Exact count of $\mathbb{F}_2$ additions performed by `fastPolarTransformWithOps`. -/
def fastPolarTransformOps (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) : ℕ :=
  (fastPolarTransformWithOps t u).2
/-- Definitional expansion of `fastPolarTransformOps`. -/
theorem fastPolarTransformOps_def (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) :
    fastPolarTransformOps t u = (fastPolarTransformWithOps t u).2 := by rfl
/-- Exactness of the recursive fast butterfly polar transform: `fastPolarTransform t u` equals
`u ᵥ* InformationTheory.polarTransformMatrix t`. -/
theorem fastPolarTransform_eq_vecMul (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) :
    fastPolarTransform t u = u ᵥ* polarTransformMatrix t := by
  induction t with
  | zero =>
    rw [fastPolarTransform_def, fastPolarTransformWithOps_zero,
      polarTransformMatrix_zero, Matrix.vecMul_one]
  | succ t ih =>
    ext j
    obtain ⟨⟨b, c⟩, rfl⟩ := (finProdTwoEquiv t).surjective j
    rw [fastPolarTransform_def, fastPolarTransformWithOps_succ]
    dsimp only
    rw [Equiv.symm_apply_apply]
    have hvec :
        (u ᵥ* polarTransformMatrix (t + 1)) (finProdTwoEquiv t (b, c)) =
          ∑ a : Fin (2 ^ t), ∑ d : Fin 2,
            u (finProdTwoEquiv t (a, d)) * (polarTransformMatrix t a b * arikanKernel d c) := by
      rw [Matrix.vecMul_apply, dotProduct, ← Equiv.sum_comp (finProdTwoEquiv t),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hk := congrFun (congrFun
        (polarTransformMatrix_succ_submatrix_finProdTwoEquiv t) (a, d)) (b, c)
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at hk
      rw [Matrix.col_apply, hk]
    rw [hvec]
    fin_cases c
    · simp only [Fin.zero_eta, ↓reduceIte, ← fastPolarTransform_def, ih, Matrix.vecMul_apply,
        dotProduct, Matrix.col_apply, Fin.sum_univ_two, Fin.isValue,
        arikanKernel_zero_zero, arikanKernel_one_zero, mul_one]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, ← fastPolarTransform_def, ih,
        Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Fin.sum_univ_two, Fin.isValue,
        arikanKernel_zero_one, arikanKernel_one_one, mul_zero, mul_one, zero_add]

/-- The recursive fast butterfly polar transform performs exactly `t * 2 ^ (t - 1)` $\mathbb{F}_2$
additions. -/
theorem fastPolarTransformOps_eq (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) :
    fastPolarTransformOps t u = t * 2 ^ (t - 1) := by
  induction t with
  | zero => rw [fastPolarTransformOps_def, fastPolarTransformWithOps_zero]; simp
  | succ t ih =>
    rw [fastPolarTransformOps_def, fastPolarTransformWithOps_succ]
    dsimp only
    rw [← fastPolarTransformOps_def, ← fastPolarTransformOps_def, ih, ih]
    cases t with
    | zero => simp
    | succ t => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ 2 t]; ring

/-- Upper bound `fastPolarTransformOps t u ≤ 2 ^ t * t` ($O(2^t \cdot t)$ operations in
`polardvc.tex`, line 102). -/
theorem fastPolarTransformOps_le (t : ℕ) (u : Fin (2 ^ t) → ZMod 2) :
    fastPolarTransformOps t u ≤ 2 ^ t * t := by
  rw [fastPolarTransformOps_eq, mul_comm]
  exact Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide) (Nat.sub_le t 1))

/-- Permute and zero-pad a length-$n$ full syndrome vector `h` into a length-$2^t$ input to
`fastPolarTransform t` according to a bijective reliability sequence `R : Fin n → Fin n`. -/
def permuteSyndromeForButterfly {t n : ℕ} (_hn : n ≤ 2 ^ t) {R : Fin n → Fin n}
    (hR : Function.Bijective R) (h : Fin n → ZMod 2) (j : Fin (2 ^ t)) : ZMod 2 :=
  if hj : j.val < n then h ((Equiv.ofBijective R hR).symm ⟨j.val, hj⟩) else 0
/-- Definitional expansion of `permuteSyndromeForButterfly`. -/
theorem permuteSyndromeForButterfly_def {t n : ℕ} (hn : n ≤ 2 ^ t) {R : Fin n → Fin n}
    (hR : Function.Bijective R) (h : Fin n → ZMod 2) (j : Fin (2 ^ t)) :
    permuteSyndromeForButterfly hn hR h j =
      if hj : j.val < n then h ((Equiv.ofBijective R hR).symm ⟨j.val, hj⟩) else 0 := by rfl
/-- `permuteSyndromeForButterfly` is the zero-extension of the permuted syndrome vector. -/
theorem permuteSyndromeForButterfly_eq_extendByZero {t n : ℕ} (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) (h : Fin n → ZMod 2) :
    permuteSyndromeForButterfly hn hR h =
      extendByZeroToPowTwo hn (fun k ↦ h ((Equiv.ofBijective R hR).symm k)) := by rfl

/-- Restricting `fastPolarTransform t (permuteSyndromeForButterfly hn hR h)` to the first `n`
coordinates computes `h ᵥ* shortenedPolarInvTranspose t n hn R` exactly. -/
theorem fastPolarTransform_permuteSyndromeForButterfly {t n : ℕ} (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) (h : Fin n → ZMod 2) (i : Fin n) :
    fastPolarTransform t (permuteSyndromeForButterfly hn hR h) (Fin.castLE hn i) =
      (h ᵥ* shortenedPolarInvTranspose t n hn R) i := by
  rw [fastPolarTransform_eq_vecMul, permuteSyndromeForButterfly_eq_extendByZero,
    extendByZeroToPowTwo_vecMul_polarTransformMatrix, extendByZeroToPowTwo_castLE,
    Matrix.vecMul_apply, Matrix.vecMul_apply, dotProduct, dotProduct,
    ← (Equiv.ofBijective R hR).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  simp only [Matrix.col_apply, shortenedPolarMatrix_apply, shortenedPolarInvTranspose_apply,
    Equiv.ofBijective_apply]

/-- Fast bitplane recovery from the full syndrome (`polardvc.tex`, Section IV, lines 101–102):
applying `fastPolarTransform t` to the permuted full syndrome recovers `b` on the first `n`
coordinates in at most `2 ^ t * t` $\mathbb{F}_2$ additions. -/
theorem recover_bitplane_via_fastPolarTransform (t n : ℕ) (hn : n ≤ 2 ^ t)
    {R : Fin n → Fin n} (hR : Function.Bijective R) (b : Fin n → ZMod 2) :
    (∀ i : Fin n,
      fastPolarTransform t
        (permuteSyndromeForButterfly hn hR (b ᵥ* (shortenedPolarParityCheck t n hn R 0)ᵀ))
        (Fin.castLE hn i) = b i) ∧
      fastPolarTransformOps t
        (permuteSyndromeForButterfly hn hR (b ᵥ* (shortenedPolarParityCheck t n hn R 0)ᵀ)) ≤
        2 ^ t * t := by
  refine ⟨fun i ↦ ?_, fastPolarTransformOps_le t _⟩
  rw [fastPolarTransform_permuteSyndromeForButterfly hn hR,
    recover_bitplane_from_full_syndrome t n hn hR b]

end Papers.arxiv_2301_07566
