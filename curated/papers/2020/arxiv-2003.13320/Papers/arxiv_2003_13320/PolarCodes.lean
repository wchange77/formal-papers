module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHadamard
public import PaperLib.InformationTheory.Coding.BinaryMacWilliams
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Tactic.FinCases

/-!
# Polar Generator Matrix, Subcodes, and Split Polar Spectrum

This module formalizes the binary polar-coding foundations from Section II and Section III.B of
Kai Niu and Yan Li, "Polar Coded Diversity on Block Fading Channels via Polar Spectrum"
(`arXiv:2003.13320v1`), on canonical `TauCeti.LinearCode (ZMod 2) ι` and
`Set.weightDistribution` / `Set.splitWeightDistribution` carriers.

## Main declarations

* `Papers.arxiv_2003_13320.arikanKernel`: the $2 \times 2$ Arıkan kernel `!![1, 0; 1, 1]` over
  `ZMod 2`.
* `Papers.arxiv_2003_13320.polarMatrix`: the $2^n \times 2^n$ generator matrix
  $\mathbf{F}_N = \mathbf{F}_2^{\otimes n}$, with involution `polarMatrix_mul_self`, Plotkin
  block decomposition `polarMatrix_succ_halfSplit`, and row orthogonality
  `row_dotProduct_row_eq_zero_of_le_add`.
* `Papers.arxiv_2003_13320.polarSubcode`: the $i$-th subcode $\mathbb{C}_N^{(i)}$ as a
  `TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))`, with exact dimension `finrank_polarSubcode` and
  Euclidean duality `euclideanDual_polarSubcode`.
* `Papers.arxiv_2003_13320.polarCosetSubcode`: the $i$-th polar subcode $\mathbb{D}_N^{(i)}$
  (nonzero coset of $\mathbb{C}_N^{(i+1)}$ inside $\mathbb{C}_N^{(i)}$), with disjoint
  decomposition `polarSubcode_eq_coset_union_succ`.
* `Papers.arxiv_2003_13320.polarSpectrum` and `Papers.arxiv_2003_13320.polarSubcodeMinWeight`:
  the polar weight enumerator $A_N^{(i)}(d)$ and minimum Hamming weight $d_{\min}^{(i)}$.
* `Papers.arxiv_2003_13320.multiBlockWeightDistribution` and
  `Papers.arxiv_2003_13320.splitPolarSpectrum`: $L$-block split weight distribution and split
  polar spectrum $A_N^{(i)}(d_1, \dots, d_L)$, agreeing with `Set.splitWeightDistribution` for
  `L = 2`.

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section II.B (Eq. (1)): `arikanKernel`, `polarMatrix`, `polarEncode`.
  * Section II.C (Definition 1, Eqs. (2)–(3)): `polarSubcode`, `polarCosetSubcode`,
    `polarSpectrum`.
  * Section III.B (Definition 2): `splitPolarSpectrum`.
  * Section IV.B (line 376): `euclideanDual_polarSubcode`.

## Formalization notes

* In Definition 2 (line 236 of the source), block weights are written
  $d_l \in \llbracket 1, M \rrbracket$, whereas codewords in $\mathbb{D}_N^{(i)}$ may have zero
  weight on individual blocks ($d_l \in \llbracket 0, M \rrbracket$), as illustrated in Table I
  (`A_{16}^{(1)}(1, 0) = 8`).
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix TauCeti
open scoped Pointwise

/-! ### 1. Arıkan kernel and polar transform matrix -/

/-- The $2 \times 2$ Arıkan polarization kernel `!![1, 0; 1, 1]` over `ZMod 2`. -/
def arikanKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Definitional formula for `arikanKernel`. -/
theorem arikanKernel_def : arikanKernel = Matrix.of ![![1, 0], ![1, 1]] := by rfl

@[simp, grind =]
theorem arikanKernel_apply (a b : Fin 2) :
    arikanKernel a b = if b ≤ a then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Over `ZMod 2`, `arikanKernel` is self-inverse (`F₂ * F₂ = 1`). -/
@[simp]
theorem arikanKernel_mul_self : arikanKernel * arikanKernel = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

/-- Entrywise formula for `arikanKernel * arikanKernelᵀ`. -/
theorem arikanKernel_mul_transpose (a b : Fin 2) :
    (arikanKernel * arikanKernelᵀ) a b = if a = 1 ∧ b = 1 then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := x = 1
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> decide

private lemma boolEquivFin2_false : boolEquivFin2 false = 0 := rfl

private lemma boolEquivFin2_true : boolEquivFin2 true = 1 := rfl

/-- Big-endian bit-vector equivalence `Fin (2 ^ n) ≃ (Fin n → Fin 2)`. -/
def bitIndexEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
  (TauCeti.bigEndianBitVecEquiv n).trans (Equiv.piCongrRight fun _ ↦ boolEquivFin2)

/-- Definitional formula for `bitIndexEquiv` on coordinates. -/
theorem bitIndexEquiv_def (n : ℕ) (i : Fin (2 ^ n)) (r : Fin n) :
    bitIndexEquiv n i r = if i.1.testBit (n - 1 - r.1) then 1 else 0 := by
  simp [bitIndexEquiv, boolEquivFin2]

@[simp, grind =]
theorem bitIndexEquiv_apply (n : ℕ) (i : Fin (2 ^ n)) (r : Fin n) :
    bitIndexEquiv n i r = if i.1.testBit (n - 1 - r.1) then 1 else 0 :=
  bitIndexEquiv_def n i r

/-- Splitting `Fin (2 ^ (n + 1))` into its lower and upper halves `Fin (2 ^ n) ⊕ Fin (2 ^ n)`. -/
def halfSplitEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Definitional formula for `halfSplitEquiv`. -/
theorem halfSplitEquiv_def (n : ℕ) :
    halfSplitEquiv n = finSumFinEquiv.trans (finCongr (by ring)) := by rfl

@[simp, grind =]
theorem halfSplitEquiv_inl_val (n : ℕ) (i : Fin (2 ^ n)) :
    (halfSplitEquiv n (.inl i)).1 = i.1 := by
  simp [halfSplitEquiv]

@[simp, grind =]
theorem halfSplitEquiv_inr_val (n : ℕ) (i : Fin (2 ^ n)) :
    (halfSplitEquiv n (.inr i)).1 = 2 ^ n + i.1 := by
  simp [halfSplitEquiv, Nat.add_comm]

private lemma testBit_add_two_pow_of_lt {m n t : ℕ} (_hm : m < 2 ^ n) (ht : t < n) :
    (2 ^ n + m).testBit t = m.testBit t := by
  have h1 : (2 ^ n + m) / 2 ^ t = 2 ^ (n - t) + m / 2 ^ t := by
    have hsplit : 2 ^ n = 2 ^ t * 2 ^ (n - t) := by
      rw [← pow_add, Nat.add_sub_cancel' ht.le]
    rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos t)]
  have h2 : 2 ∣ 2 ^ (n - t) := dvd_pow_self 2 (Nat.sub_ne_zero_iff_lt.mpr ht)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1, Nat.one_and_eq_mod_two]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, zero_add, Nat.mod_mod]

private lemma bitIndexEquiv_halfSplit_inl (n : ℕ) (i : Fin (2 ^ n)) :
    bitIndexEquiv (n + 1) (halfSplitEquiv n (.inl i)) =
      Fin.cons 0 (bitIndexEquiv n i) := by
  ext r
  induction r using Fin.cases with
  | zero =>
    have hfalse : i.1.testBit n = false := Nat.testBit_eq_false_of_lt i.2
    simp [hfalse]
  | succ k =>
    simp only [bitIndexEquiv_apply, halfSplitEquiv_inl_val, Fin.val_succ, Fin.cons_succ]
    rw [show n + 1 - 1 - (k.1 + 1) = n - 1 - k.1 by omega]

private lemma bitIndexEquiv_halfSplit_inr (n : ℕ) (i : Fin (2 ^ n)) :
    bitIndexEquiv (n + 1) (halfSplitEquiv n (.inr i)) =
      Fin.cons 1 (bitIndexEquiv n i) := by
  ext r
  induction r using Fin.cases with
  | zero =>
    have htrue : (2 ^ n + i.1).testBit n = true := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt i.2]
      decide
    simp [htrue]
  | succ k =>
    have hk : n - k.1 - 1 < n := by omega
    have htb : (2 ^ n + i.1).testBit (n - k.1 - 1) = i.1.testBit (n - k.1 - 1) :=
      testBit_add_two_pow_of_lt i.2 hk
    simp only [bitIndexEquiv_apply, halfSplitEquiv_inr_val, Fin.val_succ,
      Fin.cons_succ]
    rw [show n + 1 - 1 - (k.1 + 1) = n - k.1 - 1 by omega, htb,
      show n - 1 - k.1 = n - k.1 - 1 by omega]

/-- The $2^n \times 2^n$ binary polar generator matrix $\mathbf{F}_N = \mathbf{F}_2^{\otimes n}$
indexed by `Fin (2 ^ n)` in natural order (without bit-reversal, matching Eq. (1)). -/
def polarMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  (arikanKernel.kroneckerPower (Fin n)).submatrix (bitIndexEquiv n) (bitIndexEquiv n)

/-- Definitional formula for `polarMatrix`. -/
theorem polarMatrix_def (n : ℕ) :
    polarMatrix n =
      (arikanKernel.kroneckerPower (Fin n)).submatrix (bitIndexEquiv n) (bitIndexEquiv n) := by
  rfl

@[simp, grind =]
theorem polarMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    polarMatrix n i j = ∏ r : Fin n, arikanKernel (bitIndexEquiv n i r) (bitIndexEquiv n j r) := by
  rw [polarMatrix_def, Matrix.submatrix_apply, Matrix.kroneckerPower_apply]

/-- At `n = 1`, `polarMatrix 1` coincides with `arikanKernel` up to `Fin (2^1) ≃ Fin 2`. -/
theorem polarMatrix_one (i j : Fin (2 ^ 1)) :
    polarMatrix 1 i j = arikanKernel ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ := by
  rw [polarMatrix_apply, Fin.prod_univ_one, bitIndexEquiv_apply, bitIndexEquiv_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Over `ZMod 2`, `polarMatrix n` is an involution (`F_N * F_N = 1`). -/
@[simp]
theorem polarMatrix_mul_self (n : ℕ) : polarMatrix n * polarMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin (2 ^ n), polarMatrix n i k * polarMatrix n k j =
      ∑ v : Fin n → Fin 2,
        arikanKernel.kroneckerPower (Fin n) (bitIndexEquiv n i) v *
          arikanKernel.kroneckerPower (Fin n) v (bitIndexEquiv n j) :=
    Fintype.sum_equiv (bitIndexEquiv n) _ _ fun k ↦ by
      simp [polarMatrix_apply, Matrix.kroneckerPower_apply]
  rw [hsum, ← Matrix.mul_apply, ← Matrix.kroneckerPower_mul, arikanKernel_mul_self,
    Matrix.kroneckerPower_one, Matrix.one_apply, Matrix.one_apply]
  congr 1
  exact propext (bitIndexEquiv n).injective.eq_iff

/-- Row-vector multiplication by `polarMatrix n` is an involution. -/
theorem vecMul_polarMatrix_polarMatrix (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    (u ᵥ* polarMatrix n) ᵥ* polarMatrix n = u := by
  rw [Matrix.vecMul_vecMul, polarMatrix_mul_self, Matrix.vecMul_one]

/-- Polar encoding `x = u ᵥ* F_N` (Eq. (1)) as a linear equivalence over `ZMod 2`. -/
def polarEncodeEquiv (n : ℕ) : (Fin (2 ^ n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 ^ n) → ZMod 2) where
  toFun u := u ᵥ* polarMatrix n
  invFun x := x ᵥ* polarMatrix n
  map_add' u v := by
    ext j
    simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext j
    simp [Matrix.vecMul, dotProduct, smul_eq_mul, mul_assoc, Finset.mul_sum]
  left_inv u := vecMul_polarMatrix_polarMatrix n u
  right_inv x := vecMul_polarMatrix_polarMatrix n x

/-- Definitional formula for `polarEncodeEquiv`. -/
theorem polarEncodeEquiv_def (n : ℕ) :
    (polarEncodeEquiv n : (Fin (2 ^ n) → ZMod 2) → (Fin (2 ^ n) → ZMod 2)) =
      fun u ↦ u ᵥ* polarMatrix n := by rfl

@[simp, grind =]
theorem polarEncodeEquiv_apply (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    polarEncodeEquiv n u = u ᵥ* polarMatrix n := by rfl

@[simp, grind =]
theorem polarEncodeEquiv_symm_apply (n : ℕ) (x : Fin (2 ^ n) → ZMod 2) :
    (polarEncodeEquiv n).symm x = x ᵥ* polarMatrix n := by rfl

/-- Plotkin block decomposition of `polarMatrix (n + 1)`: upper-left, lower-left, and lower-right
blocks equal `polarMatrix n`, and the upper-right block is zero. -/
theorem polarMatrix_succ_inl_inl (n : ℕ) (i j : Fin (2 ^ n)) :
    polarMatrix (n + 1) (halfSplitEquiv n (.inl i)) (halfSplitEquiv n (.inl j)) =
      polarMatrix n i j := by
  rw [polarMatrix_apply, bitIndexEquiv_halfSplit_inl, bitIndexEquiv_halfSplit_inl,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp [polarMatrix_apply]

/-- Upper-right block of `polarMatrix (n + 1)` vanishes. -/
theorem polarMatrix_succ_inl_inr (n : ℕ) (i j : Fin (2 ^ n)) :
    polarMatrix (n + 1) (halfSplitEquiv n (.inl i)) (halfSplitEquiv n (.inr j)) = 0 := by
  rw [polarMatrix_apply, bitIndexEquiv_halfSplit_inl, bitIndexEquiv_halfSplit_inr,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp

/-- Lower-left block of `polarMatrix (n + 1)` equals `polarMatrix n`. -/
theorem polarMatrix_succ_inr_inl (n : ℕ) (i j : Fin (2 ^ n)) :
    polarMatrix (n + 1) (halfSplitEquiv n (.inr i)) (halfSplitEquiv n (.inl j)) =
      polarMatrix n i j := by
  rw [polarMatrix_apply, bitIndexEquiv_halfSplit_inr, bitIndexEquiv_halfSplit_inl,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp [polarMatrix_apply]

/-- Lower-right block of `polarMatrix (n + 1)` equals `polarMatrix n`. -/
theorem polarMatrix_succ_inr_inr (n : ℕ) (i j : Fin (2 ^ n)) :
    polarMatrix (n + 1) (halfSplitEquiv n (.inr i)) (halfSplitEquiv n (.inr j)) =
      polarMatrix n i j := by
  rw [polarMatrix_apply, bitIndexEquiv_halfSplit_inr, bitIndexEquiv_halfSplit_inr,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp [polarMatrix_apply]

/-- Plotkin `[u₁ F + u₂ F | u₂ F]` decomposition of `polarEncodeEquiv (n + 1)` on the two halves
of `Fin (2 ^ (n + 1))`. -/
theorem vecMul_polarMatrix_succ_inl (n : ℕ) (u : Fin (2 ^ (n + 1)) → ZMod 2) (j : Fin (2 ^ n)) :
    (u ᵥ* polarMatrix (n + 1)) (halfSplitEquiv n (.inl j)) =
      ((fun a ↦ u (halfSplitEquiv n (.inl a))) ᵥ* polarMatrix n) j +
        ((fun a ↦ u (halfSplitEquiv n (.inr a))) ᵥ* polarMatrix n) j := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_equiv (halfSplitEquiv n).symm _
    (fun s ↦ u (halfSplitEquiv n s) * polarMatrix (n + 1) (halfSplitEquiv n s)
      (halfSplitEquiv n (.inl j))) (fun i ↦ by simp)]
  simp only [Fintype.sum_sum_type, polarMatrix_succ_inl_inl, polarMatrix_succ_inr_inl]
  simp [Matrix.vecMul, dotProduct]

/-- Plotkin second half: `(u ᵥ* F_{2N})_{N + j} = (u₂ ᵥ* F_N)_j`. -/
theorem vecMul_polarMatrix_succ_inr (n : ℕ) (u : Fin (2 ^ (n + 1)) → ZMod 2) (j : Fin (2 ^ n)) :
    (u ᵥ* polarMatrix (n + 1)) (halfSplitEquiv n (.inr j)) =
      ((fun a ↦ u (halfSplitEquiv n (.inr a))) ᵥ* polarMatrix n) j := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_equiv (halfSplitEquiv n).symm _
    (fun s ↦ u (halfSplitEquiv n s) * polarMatrix (n + 1) (halfSplitEquiv n s)
      (halfSplitEquiv n (.inr j))) (fun i ↦ by simp)]
  simp only [Fintype.sum_sum_type, polarMatrix_succ_inl_inr, mul_zero, Finset.sum_const_zero,
    zero_add, polarMatrix_succ_inr_inr]
  simp [Matrix.vecMul, dotProduct]

/-- Row dot product of `polarMatrix n`: equals `0` iff `i` and `j` share a `1`-bit. -/
theorem row_dotProduct_row_polarMatrix (n : ℕ) (i j : Fin (2 ^ n)) :
    (polarMatrix n).row i ⬝ᵥ (polarMatrix n).row j =
      if ∃ r : Fin n, bitIndexEquiv n i r = 1 ∧ bitIndexEquiv n j r = 1 then 0 else 1 := by
  have hprod : (polarMatrix n).row i ⬝ᵥ (polarMatrix n).row j =
      ∏ r : Fin n, (arikanKernel * arikanKernelᵀ) (bitIndexEquiv n i r) (bitIndexEquiv n j r) := by
    rw [dotProduct]
    have h1 : ∀ k : Fin (2 ^ n), (polarMatrix n).row i k * (polarMatrix n).row j k =
        arikanKernel.kroneckerPower (Fin n) (bitIndexEquiv n i) (bitIndexEquiv n k) *
          (arikanKernel.kroneckerPower (Fin n))ᵀ (bitIndexEquiv n k) (bitIndexEquiv n j) := by
      intro k
      simp [Matrix.row_apply, polarMatrix_apply, Matrix.kroneckerPower_apply]
    simp_rw [h1]
    rw [Fintype.sum_equiv (bitIndexEquiv n) _ (fun v ↦
      arikanKernel.kroneckerPower (Fin n) (bitIndexEquiv n i) v *
        (arikanKernel.kroneckerPower (Fin n))ᵀ v (bitIndexEquiv n j)) (fun _ ↦ rfl)]
    rw [← Matrix.mul_apply, Matrix.transpose_kroneckerPower, ← Matrix.kroneckerPower_mul,
      Matrix.kroneckerPower_apply]
  rw [hprod]
  simp_rw [arikanKernel_mul_transpose]
  by_cases hex : ∃ r : Fin n, bitIndexEquiv n i r = 1 ∧ bitIndexEquiv n j r = 1
  · simp only [hex, ↓reduceIte]
    obtain ⟨r, hr1, hr2⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr1, hr2])
  · simp only [hex, ↓reduceIte]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    split_ifs with h
    · exact absurd ⟨r, h⟩ hex
    · rfl

private lemma lt_two_pow_of_testBit_eq_false {n a : ℕ} (ha : a < 2 ^ (n + 1))
    (hbit : a.testBit n = false) : a < 2 ^ n := by
  by_contra! hge
  have h1 : 1 ≤ a / 2 ^ n := Nat.div_pos hge (Nat.two_pow_pos n)
  have h2 : a / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact ha)
  have hq : a / 2 ^ n = 1 := by omega
  have htrue : a.testBit n = true := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
  rw [htrue] at hbit
  cases hbit

private lemma exists_testBit_and_of_le_add :
    ∀ (n a b : ℕ), a < 2 ^ n → b < 2 ^ n → 2 ^ n ≤ a + b →
      ∃ t < n, a.testBit t = true ∧ b.testBit t = true
  | 0, a, b, ha, hb, hab => by omega
  | n + 1, a, b, ha, hb, hab => by
    by_cases ha_hi : a.testBit n = true <;> by_cases hb_hi : b.testBit n = true
    · exact ⟨n, Nat.lt_succ_self n, ha_hi, hb_hi⟩
    · have hb_false : b.testBit n = false := Bool.eq_false_iff.mpr hb_hi
      have hb_lt : b < 2 ^ n := lt_two_pow_of_testBit_eq_false hb hb_false
      have ha_ge : 2 ^ n ≤ a := by
        by_contra! hlt
        rw [Nat.testBit_eq_false_of_lt hlt] at ha_hi
        cases ha_hi
      have hlo : 2 ^ n ≤ (a - 2 ^ n) + b := by omega
      obtain ⟨t, ht, hta, htb⟩ := exists_testBit_and_of_le_add n (a - 2 ^ n) b (by omega) hb_lt hlo
      have hta' : a.testBit t = true := by
        rw [show a = 2 ^ n + (a - 2 ^ n) by omega, testBit_add_two_pow_of_lt (by omega) ht]
        exact hta
      exact ⟨t, Nat.lt_succ_of_lt ht, hta', htb⟩
    · have ha_false : a.testBit n = false := Bool.eq_false_iff.mpr ha_hi
      have ha_lt : a < 2 ^ n := lt_two_pow_of_testBit_eq_false ha ha_false
      have hb_ge : 2 ^ n ≤ b := by
        by_contra! hlt
        rw [Nat.testBit_eq_false_of_lt hlt] at hb_hi
        cases hb_hi
      have hlo : 2 ^ n ≤ a + (b - 2 ^ n) := by omega
      obtain ⟨t, ht, hta, htb⟩ := exists_testBit_and_of_le_add n a (b - 2 ^ n) ha_lt (by omega) hlo
      have htb' : b.testBit t = true := by
        rw [show b = 2 ^ n + (b - 2 ^ n) by omega, testBit_add_two_pow_of_lt (by omega) ht]
        exact htb
      exact ⟨t, Nat.lt_succ_of_lt ht, hta, htb'⟩
    · have ha_false : a.testBit n = false := Bool.eq_false_iff.mpr ha_hi
      have hb_false : b.testBit n = false := Bool.eq_false_iff.mpr hb_hi
      have ha_lt : a < 2 ^ n := lt_two_pow_of_testBit_eq_false ha ha_false
      have hb_lt : b < 2 ^ n := lt_two_pow_of_testBit_eq_false hb hb_false
      omega

/-- Whenever `2 ^ n ≤ i.1 + j.1`, rows `i` and `j` of `polarMatrix n` are orthogonal over
`ZMod 2`. -/
theorem row_dotProduct_row_eq_zero_of_le_add {n : ℕ} {i j : Fin (2 ^ n)}
    (h : 2 ^ n ≤ i.1 + j.1) :
    (polarMatrix n).row i ⬝ᵥ (polarMatrix n).row j = 0 := by
  obtain ⟨t, ht, hti, htj⟩ := exists_testBit_and_of_le_add n i.1 j.1 i.2 j.2 h
  rw [row_dotProduct_row_polarMatrix]
  have hex : ∃ r : Fin n, bitIndexEquiv n i r = 1 ∧ bitIndexEquiv n j r = 1 := by
    refine ⟨⟨n - 1 - t, by omega⟩, ?_, ?_⟩ <;>
      simp [bitIndexEquiv_apply, show n - 1 - (n - 1 - t) = t by omega, hti, htj]
  simp only [hex, ↓reduceIte]

/-! ### 2. Polar subcodes, coset subcodes, and duality -/

/-- The `k`-th subcode $\mathbb{C}_N^{(i)}$ (`k = i - 1`, 0-based) of length `2 ^ n`, generated by
rows `j ≥ k` of `polarMatrix n`. When `k = 2 ^ n`, this is `⊥`. -/
def polarSubcode (n k : ℕ) : LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  Submodule.span (ZMod 2) { (polarMatrix n).row j | (j : Fin (2 ^ n)) (_ : k ≤ j.1) }

/-- Definitional formula for `polarSubcode`. -/
theorem polarSubcode_def (n k : ℕ) :
    polarSubcode n k =
      Submodule.span (ZMod 2) { (polarMatrix n).row j | (j : Fin (2 ^ n)) (_ : k ≤ j.1) } := by
  rfl

private lemma row_vecMul_polarMatrix (n : ℕ) (j : Fin (2 ^ n)) :
    (polarMatrix n).row j ᵥ* polarMatrix n = Pi.single j 1 := by
  have hj : (polarMatrix n).row j = Pi.single j (1 : ZMod 2) ᵥ* polarMatrix n := by
    ext c
    rw [Matrix.row_apply, Matrix.vecMul, dotProduct, Finset.sum_eq_single j
      (fun r _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [hj, vecMul_polarMatrix_polarMatrix]

/-- Membership in `polarSubcode n k`: the inverse polar transform vanishes on indices `< k`. -/
@[simp, grind =]
theorem mem_polarSubcode_iff {n k : ℕ} {x : Fin (2 ^ n) → ZMod 2} :
    x ∈ polarSubcode n k ↔ ∀ r : Fin (2 ^ n), r.1 < k → (x ᵥ* polarMatrix n) r = 0 := by
  constructor
  · intro hx
    rw [polarSubcode_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      intro r hr
      rw [row_vecMul_polarMatrix, Pi.single_apply, ite_eq_right]
      intro h
      subst h
      omega
    | zero => simp
    | add y z _ _ ihy ihz =>
      intro r hr
      rw [Matrix.add_vecMul, Pi.add_apply, ihy r hr, ihz r hr, add_zero]
    | smul c y _ ihy =>
      intro r hr
      rw [Matrix.smul_vecMul, Pi.smul_apply, ihy r hr, smul_zero]
  · intro hx
    have hdecomp : x = ∑ j : Fin (2 ^ n), (x ᵥ* polarMatrix n) j • (polarMatrix n).row j := by
      have hx' := (vecMul_polarMatrix_polarMatrix n x).symm
      conv_lhs => rw [hx']
      rw [Matrix.vecMul_eq_sum]
      rfl
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.1 < k
    · rw [hx j hj, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Nat.le_of_not_lt hj, rfl⟩)

/-- Equivalent encoding-range characterization of `polarSubcode n k`. -/
theorem mem_polarSubcode_iff_exists_vecMul {n k : ℕ} {x : Fin (2 ^ n) → ZMod 2} :
    x ∈ polarSubcode n k ↔
      ∃ u : Fin (2 ^ n) → ZMod 2, (∀ r : Fin (2 ^ n), r.1 < k → u r = 0) ∧
        u ᵥ* polarMatrix n = x := by
  rw [mem_polarSubcode_iff]
  constructor
  · intro hx
    exact ⟨x ᵥ* polarMatrix n, hx, vecMul_polarMatrix_polarMatrix n x⟩
  · rintro ⟨u, hu, rfl⟩
    simpa [vecMul_polarMatrix_polarMatrix] using hu

/-- At `k = 0` (`i = 1`), `polarSubcode n 0 = ⊤`. -/
@[simp]
theorem polarSubcode_zero (n : ℕ) : polarSubcode n 0 = ⊤ := by
  ext x; simp

/-- At `k = 2 ^ n`, `polarSubcode n (2 ^ n) = ⊥`. -/
@[simp]
theorem polarSubcode_two_pow (n : ℕ) : polarSubcode n (2 ^ n) = ⊥ := by
  ext x
  simp only [mem_polarSubcode_iff, Submodule.mem_bot]
  constructor
  · intro h
    rw [← vecMul_polarMatrix_polarMatrix n x]
    have hu : x ᵥ* polarMatrix n = 0 := funext fun r ↦ h r r.2
    rw [hu, Matrix.zero_vecMul]
  · rintro rfl; simp

/-- The last nontrivial subcode `polarSubcode n (2 ^ n - 1)` is the repetition code `{0, 1}`. -/
theorem polarSubcode_two_pow_sub_one (n : ℕ) :
    polarSubcode n (2 ^ n - 1) = repetitionCode (ZMod 2) (Fin (2 ^ n)) := by
  have hlast : (polarMatrix n).row ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ =
      fun _ ↦ 1 := by
    ext j
    rw [Matrix.row_apply, polarMatrix_apply]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hbit : ((2 ^ n - 1 : ℕ).testBit (n - 1 - r.1)) = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp only [bitIndexEquiv_apply, hbit, ite_true]
    cases j.1.testBit (n - 1 - r.1) <;> decide
  rw [polarSubcode_def]
  have hset : { (polarMatrix n).row j | (j : Fin (2 ^ n)) (_ : 2 ^ n - 1 ≤ j.1) } =
      {fun _ : Fin (2 ^ n) ↦ (1 : ZMod 2)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj_eq : j = ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ :=
        Fin.ext (show j.1 = 2 ^ n - 1 by have := j.2; omega)
      rw [hj_eq, hlast]
    · rintro rfl
      exact ⟨⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩, le_rfl, hlast⟩
  rw [hset]
  ext x
  rw [Submodule.mem_span_singleton, TauCeti.mem_repetitionCode]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, funext fun _ ↦ by simp⟩
  · rintro ⟨c, hc⟩; refine ⟨c, funext fun j ↦ ?_⟩; simpa using congrFun hc j

/-- `polarSubcode n` is antitone in `k`. -/
theorem polarSubcode_antitone (n : ℕ) : Antitone (polarSubcode n) := by
  intro a b hab x hx
  rw [mem_polarSubcode_iff] at hx ⊢
  exact fun r hr ↦ hx r (lt_of_lt_of_le hr hab)

/-- Exact dimension of `polarSubcode n k`: `2 ^ n - k`. -/
theorem finrank_polarSubcode (n k : ℕ) :
    Module.finrank (ZMod 2) (polarSubcode n k) = 2 ^ n - k := by
  let S : LinearCode (ZMod 2) (Fin (2 ^ n)) :=
    { carrier := { u | ∀ r : Fin (2 ^ n), r.1 < k → u r = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb r hr ↦ by simp [ha r hr, hb r hr]
      smul_mem' := fun c _ ha r hr ↦ by simp [ha r hr] }
  have hmap : polarSubcode n k = S.map (polarEncodeEquiv n).toLinearMap := by
    ext x
    rw [Submodule.mem_map_equiv, mem_polarSubcode_iff]
    simp [S, polarEncodeEquiv_symm_apply]
  rw [hmap, LinearEquiv.finrank_map_eq]
  have hS : S = Submodule.span (ZMod 2)
      (Set.range fun j : { j : Fin (2 ^ n) // k ≤ j.1 } ↦
        (Pi.single j.1 (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2)) := by
    ext u
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · intro hu
      refine ⟨fun j ↦ u j.1, funext fun r ↦ ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hr : r.1 < k
      · rw [hu r hr]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hj : k ≤ j.1.1 := j.2
          have hne : r ≠ j.1 := fun h ↦ by subst h; omega
          simp [hne]
      · have hle : k ≤ r.1 := Nat.le_of_not_lt hr
        rw [Finset.sum_eq_single ⟨r, hle⟩]
        · simp
        · intro j _ hjne
          have hne : j.1 ≠ r := fun h ↦ hjne (Subtype.ext h)
          simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rintro ⟨c, rfl⟩ r hr
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : k ≤ j.1.1 := j.2
        have hne : r ≠ j.1 := fun h ↦ by subst h; omega
        simp [hne]
  have hli : LinearIndependent (ZMod 2)
      (fun j : { j : Fin (2 ^ n) // k ≤ j.1 } ↦
        (Pi.single j.1 (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun hc j.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hjne
      have hne : j'.1 ≠ j.1 := fun h' ↦ hjne (Subtype.ext h')
      simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hS, finrank_span_eq_card hli, Fintype.card_subtype]
  have hcard : #{ j : Fin (2 ^ n) | k ≤ j.1 } = 2 ^ n - k := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    have heq : (Finset.univ.filter fun j : Fin (2 ^ n) ↦ k ≤ j.1).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico k (2 ^ n) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
      · rintro ⟨hk, hm⟩; exact ⟨⟨m, hm⟩, hk, rfl⟩
    rw [heq, Nat.card_Ico]
  exact hcard

/-- Exact cardinality of `polarSubcode n k`: `2 ^ (2 ^ n - k)`. -/
theorem natCard_polarSubcode (n k : ℕ) :
    Nat.card (polarSubcode n k) = 2 ^ (2 ^ n - k) := by
  rw [TauCeti.natCard_binaryLinearCode, finrank_polarSubcode]

/-- **Euclidean duality of polar subcodes** (Section IV.B, line 376):
`(polarSubcode n k)⊥ = polarSubcode n (2 ^ n - k)` for all `k ≤ 2 ^ n` (and in fact all `k`).
In 1-based paper indexing `k = i - 1`, `2 ^ n - k = (N + 2 - i) - 1`. -/
theorem euclideanDual_polarSubcode (n k : ℕ) :
    Submodule.euclideanDual (polarSubcode n k) = polarSubcode n (2 ^ n - k) := by
  have hle : polarSubcode n (2 ^ n - k) ≤ Submodule.euclideanDual (polarSubcode n k) := by
    rw [polarSubcode_def, Submodule.span_le]
    rintro y ⟨j', hj', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual']
    intro x hx
    rw [polarSubcode_def] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [dotProduct_comm]
      exact row_dotProduct_row_eq_zero_of_le_add (by omega)
    | zero => simp
    | add a b _ _ iha ihb => rw [dotProduct_add, iha, ihb, add_zero]
    | smul c a _ iha => rw [dotProduct_smul, iha, smul_zero]
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdual := Submodule.finrank_add_finrank_euclideanDual (polarSubcode n k)
  rw [finrank_polarSubcode, Fintype.card_fin] at hdual
  rw [finrank_polarSubcode]
  omega

/-- 1-based version of `euclideanDual_polarSubcode`: for `2 ≤ i ≤ 2 ^ n`,
$\mathbb{C}_N^{\perp(i)} = \mathbb{C}_N^{(N + 2 - i)}$. -/
theorem euclideanDual_polarSubcode_oneBased {n i : ℕ} (hi : 2 ≤ i) (hiN : i ≤ 2 ^ n) :
    Submodule.euclideanDual (polarSubcode n (i - 1)) =
      polarSubcode n (2 ^ n + 2 - i - 1) := by
  rw [euclideanDual_polarSubcode]
  congr 1
  omega

/-- The `j`-th polar coset subcode $\mathbb{D}_N^{(i)}$ (`j = ⟨i - 1, _⟩`, 0-based) of length
`2 ^ n`: codewords `u ᵥ* F_N` with `u r = 0` for `r < j` and `u j = 1`. -/
def polarCosetSubcode (n : ℕ) (j : Fin (2 ^ n)) : Set (Fin (2 ^ n) → ZMod 2) :=
  { x | (∀ r : Fin (2 ^ n), r.1 < j.1 → (x ᵥ* polarMatrix n) r = 0) ∧
    (x ᵥ* polarMatrix n) j = 1 }

/-- Definitional formula for `polarCosetSubcode`. -/
theorem polarCosetSubcode_def (n : ℕ) (j : Fin (2 ^ n)) :
    polarCosetSubcode n j =
      { x | (∀ r : Fin (2 ^ n), r.1 < j.1 → (x ᵥ* polarMatrix n) r = 0) ∧
        (x ᵥ* polarMatrix n) j = 1 } := by rfl

@[simp, grind =]
theorem mem_polarCosetSubcode_iff {n : ℕ} {j : Fin (2 ^ n)} {x : Fin (2 ^ n) → ZMod 2} :
    x ∈ polarCosetSubcode n j ↔
      (∀ r : Fin (2 ^ n), r.1 < j.1 → (x ᵥ* polarMatrix n) r = 0) ∧
        (x ᵥ* polarMatrix n) j = 1 := by
  rw [polarCosetSubcode_def]
  rfl

/-- Equivalent encoding-range characterization of `polarCosetSubcode`. -/
theorem mem_polarCosetSubcode_iff_exists_vecMul {n : ℕ} {j : Fin (2 ^ n)}
    {x : Fin (2 ^ n) → ZMod 2} :
    x ∈ polarCosetSubcode n j ↔
      ∃ u : Fin (2 ^ n) → ZMod 2,
        (∀ r : Fin (2 ^ n), r.1 < j.1 → u r = 0) ∧ u j = 1 ∧ u ᵥ* polarMatrix n = x := by
  rw [mem_polarCosetSubcode_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨x ᵥ* polarMatrix n, h1, h2, vecMul_polarMatrix_polarMatrix n x⟩
  · rintro ⟨u, h1, h2, rfl⟩
    simpa [vecMul_polarMatrix_polarMatrix] using ⟨h1, h2⟩

/-- `polarCosetSubcode n j` is the coset of `polarSubcode n (j.1 + 1)` shifted by row `j` of
`polarMatrix n`. -/
theorem polarCosetSubcode_eq_vadd (n : ℕ) (j : Fin (2 ^ n)) :
    polarCosetSubcode n j =
      (polarMatrix n).row j +ᵥ (polarSubcode n (j.1 + 1) : Set (Fin (2 ^ n) → ZMod 2)) := by
  ext x
  rw [mem_polarCosetSubcode_iff, Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe,
    mem_polarSubcode_iff]
  have hneg : -(polarMatrix n).row j +ᵥ x = x - (polarMatrix n).row j := by
    rw [vadd_eq_add, add_comm, sub_eq_add_neg]
  rw [hneg]
  simp_rw [Matrix.sub_vecMul, Pi.sub_apply, row_vecMul_polarMatrix]
  constructor
  · rintro ⟨h1, h2⟩ r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · have hrj : r ≠ j := Fin.ne_of_lt hlt
      simp [h1 r hlt, hrj]
    · have hrj : r = j := Fin.ext heq
      simp [hrj, h2]
  · intro h
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · have hr' := h r (Nat.lt_succ_of_lt hr)
      have hrj : r ≠ j := Fin.ne_of_lt hr
      simpa [hrj] using hr'
    · have hj' := h j (Nat.lt_succ_self j.1)
      simp only [Pi.single_eq_same, sub_eq_zero] at hj'
      exact hj'

/-- Every codeword in `polarCosetSubcode n j` is nonzero. -/
theorem zero_notMem_polarCosetSubcode (n : ℕ) (j : Fin (2 ^ n)) :
    (0 : Fin (2 ^ n) → ZMod 2) ∉ polarCosetSubcode n j := by
  intro h
  rw [mem_polarCosetSubcode_iff, Matrix.zero_vecMul, Pi.zero_apply] at h
  exact one_ne_zero h.2.symm

/-- Row `j` belongs to `polarCosetSubcode n j`. -/
theorem row_mem_polarCosetSubcode (n : ℕ) (j : Fin (2 ^ n)) :
    (polarMatrix n).row j ∈ polarCosetSubcode n j := by
  rw [polarCosetSubcode_eq_vadd]
  exact ⟨0, (polarSubcode n (j.1 + 1)).zero_mem, add_zero _⟩

/-- `polarCosetSubcode n j` is nonempty. -/
theorem polarCosetSubcode_nonempty (n : ℕ) (j : Fin (2 ^ n)) :
    (polarCosetSubcode n j).Nonempty :=
  ⟨(polarMatrix n).row j, row_mem_polarCosetSubcode n j⟩

/-- Cardinality of `polarCosetSubcode n j`: `2 ^ (2 ^ n - (j.1 + 1))`. -/
theorem natCard_polarCosetSubcode (n : ℕ) (j : Fin (2 ^ n)) :
    Nat.card (polarCosetSubcode n j) = 2 ^ (2 ^ n - (j.1 + 1)) := by
  rw [polarCosetSubcode_eq_vadd]
  have heq : Nat.card ((polarMatrix n).row j +ᵥ
      (polarSubcode n (j.1 + 1) : Set (Fin (2 ^ n) → ZMod 2))) =
      Nat.card (polarSubcode n (j.1 + 1)) :=
    Nat.card_congr
      ⟨fun x ↦ ⟨x.1 - (polarMatrix n).row j, by
        have hx2 := Set.mem_vadd_set_iff_neg_vadd_mem.mp x.2
        simp only [vadd_eq_add] at hx2
        rwa [sub_eq_add_neg, add_comm x.1]⟩,
      fun y ↦ ⟨(polarMatrix n).row j + y.1, ⟨y.1, y.2, rfl⟩⟩,
      fun x ↦ Subtype.ext (by simp [add_sub_cancel]),
      fun y ↦ Subtype.ext (by simp [add_sub_cancel_left])⟩
  rw [heq, natCard_polarSubcode]

/-- Disjointness of `polarCosetSubcode n j` and `polarSubcode n (j.1 + 1)`. -/
theorem disjoint_polarCosetSubcode_polarSubcode_succ (n : ℕ) (j : Fin (2 ^ n)) :
    Disjoint (polarCosetSubcode n j) (polarSubcode n (j.1 + 1) : Set (Fin (2 ^ n) → ZMod 2)) := by
  rw [Set.disjoint_left]
  intro x hxD hxC
  rw [mem_polarCosetSubcode_iff] at hxD
  rw [SetLike.mem_coe, mem_polarSubcode_iff] at hxC
  have h0 := hxC j (Nat.lt_succ_self j.1)
  rw [hxD.2] at h0
  exact one_ne_zero h0

/-- Union decomposition (Lemma 2 at the set level):
`C_N^{(i)} = D_N^{(i)} ∪ C_N^{(i+1)}`. -/
theorem polarSubcode_eq_coset_union_succ (n : ℕ) (j : Fin (2 ^ n)) :
    (polarSubcode n j.1 : Set (Fin (2 ^ n) → ZMod 2)) =
      polarCosetSubcode n j ∪ (polarSubcode n (j.1 + 1) : Set (Fin (2 ^ n) → ZMod 2)) := by
  ext x
  simp only [Set.mem_union, SetLike.mem_coe, mem_polarSubcode_iff, mem_polarCosetSubcode_iff]
  constructor
  · intro h
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) ((x ᵥ* polarMatrix n) j) with h0 | h1
    · right
      intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · exact h r hlt
      · exact Fin.ext heq ▸ h0
    · left; exact ⟨h, h1⟩
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact fun r hr ↦ h r (Nat.lt_succ_of_lt hr)

/-! ### 3. Polar spectrum, minimum weight, and split polar spectrum -/

/-- The polar spectrum $A_N^{(i)}(d)$: number of codewords of Hamming weight `d` in
`polarCosetSubcode n j` (using `Set.weightDistribution`). -/
noncomputable def polarSpectrum (n : ℕ) (j : Fin (2 ^ n)) (d : ℕ) : ℕ :=
  (polarCosetSubcode n j).weightDistribution d

/-- Definitional formula for `polarSpectrum`. -/
theorem polarSpectrum_def (n : ℕ) (j : Fin (2 ^ n)) (d : ℕ) :
    polarSpectrum n j d = (polarCosetSubcode n j).weightDistribution d := by rfl

/-- Minimum Hamming distance $d_{\min}^{(i)}$ of the polar subcode `polarCosetSubcode n j`. -/
noncomputable def polarSubcodeMinWeight (n : ℕ) (j : Fin (2 ^ n)) : ℕ :=
  ((Set.toFinite (polarCosetSubcode n j)).toFinset.image hammingNorm).min'
    (Finset.Nonempty.image (by
      obtain ⟨x, hx⟩ := polarCosetSubcode_nonempty n j
      exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩) _)

/-- Definitional formula for `polarSubcodeMinWeight`. -/
theorem polarSubcodeMinWeight_def (n : ℕ) (j : Fin (2 ^ n)) :
    polarSubcodeMinWeight n j =
      ((Set.toFinite (polarCosetSubcode n j)).toFinset.image hammingNorm).min'
        (Finset.Nonempty.image (by
          obtain ⟨x, hx⟩ := polarCosetSubcode_nonempty n j
          exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩) _) := by rfl

/-- Every codeword in `polarCosetSubcode n j` has Hamming weight at least
`polarSubcodeMinWeight`. -/
theorem polarSubcodeMinWeight_le_of_mem {n : ℕ} {j : Fin (2 ^ n)} {x : Fin (2 ^ n) → ZMod 2}
    (hx : x ∈ polarCosetSubcode n j) :
    polarSubcodeMinWeight n j ≤ hammingNorm x :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hx))

/-- There exists a codeword in `polarCosetSubcode n j` achieving `polarSubcodeMinWeight n j`. -/
theorem exists_mem_polarCosetSubcode_hammingNorm_eq (n : ℕ) (j : Fin (2 ^ n)) :
    ∃ x ∈ polarCosetSubcode n j, hammingNorm x = polarSubcodeMinWeight n j := by
  have hne : ((Set.toFinite (polarCosetSubcode n j)).toFinset.image hammingNorm).Nonempty :=
    Finset.Nonempty.image (by
      obtain ⟨x, hx⟩ := polarCosetSubcode_nonempty n j
      exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩) _
  have hmem := Finset.min'_mem
    ((Set.toFinite (polarCosetSubcode n j)).toFinset.image hammingNorm) hne
  obtain ⟨x, hx, hwt⟩ := Finset.mem_image.mp hmem
  exact ⟨x, (Set.Finite.mem_toFinset _).mp hx, hwt⟩

/-- The minimum Hamming weight of `polarCosetSubcode n j` is strictly positive (`1 ≤ d_min`). -/
theorem polarSubcodeMinWeight_pos (n : ℕ) (j : Fin (2 ^ n)) :
    0 < polarSubcodeMinWeight n j := by
  obtain ⟨x, hx, hwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq n j
  rw [← hwt, hammingNorm_pos_iff]
  intro hx0
  subst hx0
  exact zero_notMem_polarCosetSubcode n j hx

/-- `polarSpectrum` vanishes below `polarSubcodeMinWeight`. -/
theorem polarSpectrum_eq_zero_of_lt {n : ℕ} {j : Fin (2 ^ n)} {d : ℕ}
    (hd : d < polarSubcodeMinWeight n j) : polarSpectrum n j d = 0 := by
  by_contra hne
  obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
  have hle := polarSubcodeMinWeight_le_of_mem hx
  omega

/-- `polarSpectrum` vanishes above `2 ^ n`. -/
theorem polarSpectrum_eq_zero_of_gt {n : ℕ} {j : Fin (2 ^ n)} {d : ℕ}
    (hd : 2 ^ n < d) : polarSpectrum n j d = 0 :=
  Set.weightDistribution_eq_zero_of_card_lt (by simpa using hd)

/-- Summing `polarSpectrum n j d` over `d ∈ [d_min, 2^n]` gives
`Nat.card (polarCosetSubcode n j)`. -/
theorem sum_polarSpectrum_Icc (n : ℕ) (j : Fin (2 ^ n)) :
    ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n), polarSpectrum n j d =
      Nat.card (polarCosetSubcode n j) := by
  have htot := Set.sum_weightDistribution (Set.toFinite (polarCosetSubcode n j))
  rw [Fintype.card_fin] at htot
  rw [← htot]
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
  · simp only [Finset.mem_Icc] at hd
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at hd
    rw [Finset.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact polarSpectrum_eq_zero_of_lt hlt
    · omega

/-- Block coordinate map `Fin L × Fin M ≃ Fin N` for `hN : L * M = N`. -/
def blockCoordEquiv {L M N : ℕ} (hN : L * M = N) : Fin L × Fin M ≃ Fin N :=
  finProdFinEquiv.trans (finCongr hN)

/-- Definitional formula for `blockCoordEquiv`. -/
theorem blockCoordEquiv_def {L M N : ℕ} (hN : L * M = N) :
    blockCoordEquiv hN = finProdFinEquiv.trans (finCongr hN) := by rfl

/-- The `l`-th block subvector of `x : Fin N → ZMod 2` under `hN : L * M = N`. -/
def blockSlice {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) (l : Fin L) : Fin M → ZMod 2 :=
  fun k ↦ x (blockCoordEquiv hN (l, k))

/-- Definitional formula for `blockSlice`. -/
theorem blockSlice_def {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) (l : Fin L) :
    blockSlice hN x l = fun k ↦ x (blockCoordEquiv hN (l, k)) := by rfl

@[simp, grind =]
theorem blockSlice_apply {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) (l : Fin L)
    (k : Fin M) :
    blockSlice hN x l k = x (blockCoordEquiv hN (l, k)) := by rfl

/-- Block-wise Hamming weight vector `(d₁, ..., d_L)` of a codeword `x`. -/
def blockWeightVec {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) : Fin L → ℕ :=
  fun l ↦ hammingNorm (blockSlice hN x l)

/-- Definitional formula for `blockWeightVec`. -/
theorem blockWeightVec_def {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) :
    blockWeightVec hN x = fun l ↦ hammingNorm (blockSlice hN x l) := by rfl

@[simp, grind =]
theorem blockWeightVec_apply {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) (l : Fin L) :
    blockWeightVec hN x l = hammingNorm (blockSlice hN x l) := by rfl

/-- The sum of block weights equals the total Hamming weight `hammingNorm x`. -/
theorem sum_blockWeightVec {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) :
    ∑ l : Fin L, blockWeightVec hN x l = hammingNorm x := by
  rw [← Equiv.hammingNorm_comp (blockCoordEquiv hN) x]
  simp only [blockWeightVec_apply, blockSlice_def, hammingNorm, Finset.card_filter]
  rw [← Fintype.sum_prod_type']
  rfl

/-- Each block weight is at most `M`. -/
theorem blockWeightVec_le {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) (l : Fin L) :
    blockWeightVec hN x l ≤ M := by
  simpa [blockWeightVec_apply] using hammingNorm_le_card_fintype (x := blockSlice hN x l)

/-- Block-wise Hamming distance vector between two codewords `x` and `y`. -/
def blockHammingDistVec {L M N : ℕ} (hN : L * M = N) (x y : Fin N → ZMod 2) : Fin L → ℕ :=
  fun l ↦ hammingDist (blockSlice hN x l) (blockSlice hN y l)

/-- Definitional formula for `blockHammingDistVec`. -/
theorem blockHammingDistVec_def {L M N : ℕ} (hN : L * M = N) (x y : Fin N → ZMod 2) :
    blockHammingDistVec hN x y =
      fun l ↦ hammingDist (blockSlice hN x l) (blockSlice hN y l) := by rfl

@[simp, grind =]
theorem blockHammingDistVec_apply {L M N : ℕ} (hN : L * M = N) (x y : Fin N → ZMod 2) (l : Fin L) :
    blockHammingDistVec hN x y l = hammingDist (blockSlice hN x l) (blockSlice hN y l) := by rfl

/-- From the all-zero word `0`, `blockHammingDistVec hN 0 x = blockWeightVec hN x`. -/
@[simp]
theorem blockHammingDistVec_zero_left {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) :
    blockHammingDistVec hN 0 x = blockWeightVec hN x := by
  ext l
  have hzero : blockSlice hN 0 l = 0 := rfl
  rw [blockHammingDistVec_apply, blockWeightVec_apply, hzero, hammingDist_zero_left]

/-- Multi-block split weight distribution of a binary word set `C : Set (Fin N → ZMod 2)`
partitioned into `L` blocks of size `M` (`L * M = N`). -/
noncomputable def multiBlockWeightDistribution {L M N : ℕ} (hN : L * M = N)
    (C : Set (Fin N → ZMod 2)) (d : Fin L → ℕ) : ℕ :=
  Nat.card { x : Fin N → ZMod 2 // x ∈ C ∧ blockWeightVec hN x = d }

/-- Definitional formula for `multiBlockWeightDistribution`. -/
theorem multiBlockWeightDistribution_def {L M N : ℕ} (hN : L * M = N)
    (C : Set (Fin N → ZMod 2)) (d : Fin L → ℕ) :
    multiBlockWeightDistribution hN C d =
      Nat.card { x : Fin N → ZMod 2 // x ∈ C ∧ blockWeightVec hN x = d } := by rfl

/-- Finite filter representation of `multiBlockWeightDistribution`. -/
theorem multiBlockWeightDistribution_eq_card_filter {L M N : ℕ} (hN : L * M = N)
    (C : Set (Fin N → ZMod 2)) (d : Fin L → ℕ) :
    multiBlockWeightDistribution hN C d =
      #{ x ∈ (Set.toFinite C).toFinset | blockWeightVec hN x = d } := by
  refine (Nat.card_eq_card_finite_toFinset ((Set.toFinite C).subset
    (t := { x | x ∈ C ∧ blockWeightVec hN x = d }) fun _ hx ↦ hx.1)).trans ?_
  congr 1
  ext x
  simp

/-- Left-half coordinate subset `{0, ..., M - 1} : Finset (Fin (2 * M))`. -/
def leftHalfFinset (M : ℕ) : Finset (Fin (2 * M)) :=
  Finset.univ.filter fun r : Fin (2 * M) ↦ r.1 < M

/-- Definitional formula for `leftHalfFinset`. -/
theorem leftHalfFinset_def (M : ℕ) :
    leftHalfFinset M = Finset.univ.filter fun r : Fin (2 * M) ↦ r.1 < M := by rfl

@[simp, grind =]
theorem mem_leftHalfFinset_iff {M : ℕ} {r : Fin (2 * M)} :
    r ∈ leftHalfFinset M ↔ r.1 < M := by
  simp [leftHalfFinset]

/-- Cardinality of `leftHalfFinset M` is `M`. -/
@[simp]
theorem card_leftHalfFinset (M : ℕ) : (leftHalfFinset M).card = M := by
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  have heq : (leftHalfFinset M).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range M := by
    ext m
    simp only [Finset.mem_map, mem_leftHalfFinset_iff, Function.Embedding.coeFn_mk,
      Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [heq, Finset.card_range]

/-- Cardinality of `(leftHalfFinset M)ᶜ` is `M`. -/
@[simp]
theorem card_leftHalfFinset_compl (M : ℕ) : (leftHalfFinset M)ᶜ.card = M := by
  have h := Finset.card_compl (leftHalfFinset M)
  rw [Fintype.card_fin, card_leftHalfFinset] at h
  omega

private lemma blockCoordEquiv_two_zero_val {M N : ℕ} (hN : 2 * M = N) (k : Fin M) :
    (blockCoordEquiv hN (0, k)).1 = k.1 := by
  simp [blockCoordEquiv, finProdFinEquiv]

private lemma blockCoordEquiv_two_one_val {M N : ℕ} (hN : 2 * M = N) (k : Fin M) :
    (blockCoordEquiv hN (1, k)).1 = M + k.1 := by
  simp [blockCoordEquiv, finProdFinEquiv, Nat.add_comm]

/-- For `L = 2`, `multiBlockWeightDistribution` agrees with `PaperLib`'s canonical
`Set.splitWeightDistribution C (leftHalfFinset M) d₀ d₁`. -/
theorem multiBlockWeightDistribution_two_eq_splitWeightDistribution {M N : ℕ}
    (hN : 2 * M = N) (C : Set (Fin N → ZMod 2)) (d : Fin 2 → ℕ) :
    multiBlockWeightDistribution hN C d =
      C.splitWeightDistribution ((leftHalfFinset M).map (finCongr hN).toEmbedding) (d 0) (d 1) := by
  rw [multiBlockWeightDistribution_eq_card_filter,
    Set.splitWeightDistribution_eq_card_filter (Set.toFinite C)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, and_congr_right_iff]
  intro _
  have h0 : blockWeightVec hN x 0 =
      (((leftHalfFinset M).map (finCongr hN).toEmbedding).filter fun r ↦ x r ≠ 0).card := by
    rw [blockWeightVec_apply, hammingNorm]
    refine Finset.card_bij (fun k _ ↦ blockCoordEquiv hN (0, k)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSlice_apply, ne_eq] at hk ⊢
      refine ⟨Finset.mem_map.mpr ⟨⟨k.1, by omega⟩, ?_, Fin.ext ?_⟩, hk⟩
      · simp
      · simp [blockCoordEquiv_two_zero_val]
    · intro k₁ _ k₂ _ heq
      exact congrArg Prod.snd ((blockCoordEquiv hN).injective heq)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_map, mem_leftHalfFinset_iff,
        Equiv.coe_toEmbedding, ne_eq] at hr
      obtain ⟨⟨a, ha, rfl⟩, hne⟩ := hr
      have hcoord : blockCoordEquiv hN (0, ⟨a.1, ha⟩) = finCongr hN a :=
        Fin.ext (by simp [blockCoordEquiv_two_zero_val])
      refine ⟨⟨a.1, ha⟩, ?_, hcoord⟩
      simpa [hcoord] using hne
  have h1 : blockWeightVec hN x 1 =
      (((leftHalfFinset M).map (finCongr hN).toEmbedding)ᶜ.filter fun r ↦ x r ≠ 0).card := by
    rw [blockWeightVec_apply, hammingNorm]
    refine Finset.card_bij (fun k _ ↦ blockCoordEquiv hN (1, k)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSlice_apply, ne_eq] at hk ⊢
      refine ⟨Finset.mem_compl.mpr ?_, hk⟩
      intro hm
      obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp hm
      have hval := congrArg Fin.val haeq
      simp only [Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast,
        blockCoordEquiv_two_one_val] at hval
      rw [mem_leftHalfFinset_iff] at ha
      omega
    · intro k₁ _ k₂ _ heq
      exact congrArg Prod.snd ((blockCoordEquiv hN).injective heq)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, mem_leftHalfFinset_iff,
        Equiv.coe_toEmbedding, not_exists, not_and, ne_eq] at hr
      have hge : M ≤ r.1 := by
        by_contra! hlt
        exact hr.1 ⟨r.1, by omega⟩ hlt (Fin.ext rfl)
      have hlt' : r.1 - M < M := by omega
      have hcoord : blockCoordEquiv hN (1, ⟨r.1 - M, hlt'⟩) = r :=
        Fin.ext (by simp [blockCoordEquiv_two_one_val, Nat.add_sub_of_le hge])
      refine ⟨⟨r.1 - M, hlt'⟩, ?_, hcoord⟩
      simpa [hcoord] using hr.2
  rw [← h0, ← h1]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    ext l
    fin_cases l <;> assumption

/-- Summing `multiBlockWeightDistribution` over partitions summing to `d` recovers
`C.weightDistribution d`. -/
theorem sum_multiBlockWeightDistribution_eq_weightDistribution {L M N : ℕ} (hN : L * M = N)
    (C : Set (Fin N → ZMod 2)) (d : ℕ) :
    ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
        (fun w ↦ ∑ l : Fin L, w l = d), multiBlockWeightDistribution hN C w =
      C.weightDistribution d := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite C)]
  simp_rw [multiBlockWeightDistribution_eq_card_filter]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (Set.toFinite C).toFinset.filter fun x ↦ hammingNorm x = d)
    (f := blockWeightVec hN)
    (t := (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
      (fun w ↦ ∑ l : Fin L, w l = d))
    (fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Nat.lt_succ_iff] at hx ⊢
      exact ⟨fun l ↦ blockWeightVec_le hN x l, (sum_blockWeightVec hN x).trans hx.2⟩)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff,
    Set.Finite.mem_toFinset] at hw ⊢
  constructor
  · rintro ⟨hxC, hwt⟩
    refine ⟨⟨hxC, ?_⟩, hwt⟩
    rw [← sum_blockWeightVec hN x, hwt, hw.2]
  · rintro ⟨⟨hxC, _⟩, hwt⟩
    exact ⟨hxC, hwt⟩

/-- The **split polar spectrum** $A_N^{(i)}(d_1, \dots, d_L)$ of `polarCosetSubcode n j` under
an $L$-block partition $2^n = L \cdot M$ (Definition 2, line 235). -/
noncomputable def splitPolarSpectrum (n L M : ℕ) (hN : L * M = 2 ^ n)
    (j : Fin (2 ^ n)) (d : Fin L → ℕ) : ℕ :=
  multiBlockWeightDistribution hN (polarCosetSubcode n j) d

/-- Definitional formula for `splitPolarSpectrum`. -/
theorem splitPolarSpectrum_def (n L M : ℕ) (hN : L * M = 2 ^ n)
    (j : Fin (2 ^ n)) (d : Fin L → ℕ) :
    splitPolarSpectrum n L M hN j d =
      multiBlockWeightDistribution hN (polarCosetSubcode n j) d := by rfl

/-- Summing `splitPolarSpectrum` over block partitions of total weight `d` gives `polarSpectrum`. -/
theorem sum_splitPolarSpectrum_eq_polarSpectrum (n L M : ℕ) (hN : L * M = 2 ^ n)
    (j : Fin (2 ^ n)) (d : ℕ) :
    ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
        (fun w ↦ ∑ l : Fin L, w l = d), splitPolarSpectrum n L M hN j w =
      polarSpectrum n j d :=
  sum_multiBlockWeightDistribution_eq_weightDistribution hN (polarCosetSubcode n j) d

/-- The split polar spectrum vanishes if the total block weight is below `d_min`. -/
theorem splitPolarSpectrum_eq_zero_of_sum_lt {n L M : ℕ} (hN : L * M = 2 ^ n)
    {j : Fin (2 ^ n)} {d : Fin L → ℕ} (hd : ∑ l : Fin L, d l < polarSubcodeMinWeight n j) :
    splitPolarSpectrum n L M hN j d = 0 := by
  by_contra hne
  rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter] at hne
  change _ ≠ 0 at hne
  rw [Finset.card_ne_zero] at hne
  obtain ⟨x, hx⟩ := hne
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
  have h1 := polarSubcodeMinWeight_le_of_mem hx.1
  rw [← sum_blockWeightVec hN x, hx.2] at h1
  omega

/-- The split polar spectrum vanishes if some block weight exceeds `M`. -/
theorem splitPolarSpectrum_eq_zero_of_lt {n L M : ℕ} (hN : L * M = 2 ^ n)
    {j : Fin (2 ^ n)} {d : Fin L → ℕ} {l : Fin L} (hl : M < d l) :
    splitPolarSpectrum n L M hN j d = 0 := by
  by_contra hne
  rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter] at hne
  change _ ≠ 0 at hne
  rw [Finset.card_ne_zero] at hne
  obtain ⟨x, hx⟩ := hne
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
  have hle := blockWeightVec_le hN x l
  rw [hx.2] at hle
  omega

end Papers.arxiv_2003_13320
