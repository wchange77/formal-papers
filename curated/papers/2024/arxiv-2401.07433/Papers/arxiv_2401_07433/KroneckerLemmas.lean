module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Farsiabi, Hamid Ebrahimzad, Masoud
   Ardakani, Chuandong Li, "Fast Successive-Cancellation Decoding of 2 x 2 Kernel Non-Binary
   Polar Codes: Identification, Decoding and Simplification", arXiv:2401.07433 (v1),
   https://arxiv.org/abs/2401.07433. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2401_07433.Defs
public import TauCeti.FieldTheory.Finite.Four

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum

/-!
# Kronecker Structure and Normalized Generator Lemmas

This module proves the structural matrix properties of $\mathbf{G}_2^{\otimes k}$,
$(\mathbf{G}_2^{\otimes k})^{-1}$, the facilitator matrix $\boldsymbol{\mathsf{F}}_2^{\otimes k}$,
and the normalized generator matrix $\overline{\mathbf{G}}_2^{\otimes k}$ for $2 \times 2$
non-binary polar codes, and instantiates the concrete $\mathbb{GF}(4)$ permutation and matrix
examples.

## Main declarations

* `Papers.arxiv_2401_07433.bigEndianFinEquiv`: equivalence `Fin (2 ^ k) ≃ (Fin k → Fin 2)`
  matching `InformationTheory.bigEndianDigitEquiv 2 k`.
* `Papers.arxiv_2401_07433.kronPowFin_eq_kroneckerPower`: identification of `kronPowFin A k`
  with `TauCeti`'s `Matrix.kroneckerPower (Fin k) A`.
* `Papers.arxiv_2401_07433.kronPowFin_mul`,
  `Papers.arxiv_2401_07433.polarGen_mul_polarGenInv`,
  `Papers.arxiv_2401_07433.polarGenInv_mul_polarGen`: multiplicativity of `kronPowFin` and
  explicit inverse of $\mathbf{G}_2^{\otimes k}$.
* `Papers.arxiv_2401_07433.polarGen_submatrix_halfSumEquiv`,
  `Papers.arxiv_2401_07433.polarInvFirstCol_succ`,
  `Papers.arxiv_2401_07433.polarLastRow_succ`,
  `Papers.arxiv_2401_07433.normPolarGen_entry`: recursive block structure and exact entries.
* `Papers.arxiv_2401_07433.normPolarGen_eq_facilitatorGen_col0` (Lemma 1),
  `Papers.arxiv_2401_07433.diagonal_polarInvFirstCol_mulVec_polarLastRow` (Lemma 2),
  `Papers.arxiv_2401_07433.even_card_filter_polarGen_ne_zero` (Lemma 3),
  `Papers.arxiv_2401_07433.even_card_filter_normPolarGen_ne_zero` (Lemma 3),
  `Papers.arxiv_2401_07433.normNodeCodeword_eq_diagonal_mulVec` (Lemma 4a),
  `Papers.arxiv_2401_07433.nodeCodeword_eq_smul_diagonal_normNodeCodeword` (Lemma 4b).
* `Papers.arxiv_2401_07433.gf4_example_permMul`, `Papers.arxiv_2401_07433.gf4_example_permAdd`,
  `Papers.arxiv_2401_07433.example2_normPolarGen_two`: concrete $\mathbb{GF}(4)$ permutation
  example (Example 1) and explicit $4 \times 4$ matrix check for
  $\overline{\mathbf{G}}_2^{\otimes 2}$ (Example 2).

## Source correspondence

* `NBPC_fastSCDec.tex` (`arXiv:2401.07433v1`):
  - Section III Example 1 (`L165–L193`).
  - Section IV Lemma `\label{lem1}`, Example 2 (`L304–L329`), Lemma `\label{lem_g0rN}`,
    Lemma `\label{lem_evennumber}`, and Lemma `\label{lem:c_ctilde}`.

## Formalization Notes

* Under the active LLR convention `permMul γ l θ = l (γ⁻¹ * θ)` used in Eqs. (6), (8)–(10),
  (20), (34), (40), and (43), Example 1 (`L175–L185`) evaluates `permMulMatrix α⁻¹` instead of
  `permMulMatrix α`.
* Lemma 1, Lemma 2, and the second identity of Lemma 4 literally rely on characteristic $2$
  (`CharP F 2`, i.e. $q = 2^p$);
  over general fields, alternating signs `(-1) ^ (j.1.popcount)` appear.
-/

public section

namespace Papers.arxiv_2401_07433

open scoped Matrix Kronecker
open PaperLib

section BigEndianAndKronecker

variable {F : Type*}

private lemma fin_one_eq_zero {k : ℕ} (hk : k = 0) (i : Fin (2 ^ k)) : i.1 = 0 := by
  subst hk
  have : i.1 < 1 := by simp
  omega

/-- Big-endian binary coordinate equivalence `Fin (2 ^ k) ≃ (Fin k → Fin 2)`, backed by
`InformationTheory.bigEndianDigitEquiv 2 k (by decide)`. -/
def bigEndianFinEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Fin 2) :=
  InformationTheory.bigEndianDigitEquiv 2 k (by decide)

theorem bigEndianFinEquiv_def (k : ℕ) :
    bigEndianFinEquiv k = InformationTheory.bigEndianDigitEquiv 2 k (by decide) := by
  unfold bigEndianFinEquiv
  rfl

private theorem bigEndianFinEquiv_succ_zero (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    bigEndianFinEquiv (k + 1) i 0 = (bitSplitEquiv k i).1 := by
  rw [bigEndianFinEquiv_def, InformationTheory.bigEndianDigitEquiv_apply,
    InformationTheory.bigEndianDigit_def]
  ext
  simp only [Nat.add_sub_cancel, Fin.val_zero, tsub_zero, bitSplitEquiv_fst_val]
  rw [Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
  simpa [pow_succ', mul_comm] using i.isLt

private theorem bigEndianFinEquiv_succ_succ (k : ℕ) (i : Fin (2 ^ (k + 1))) (m : Fin k) :
    bigEndianFinEquiv (k + 1) i m.succ = bigEndianFinEquiv k (bitSplitEquiv k i).2 m := by
  rw [bigEndianFinEquiv_def, bigEndianFinEquiv_def,
    InformationTheory.bigEndianDigitEquiv_apply, InformationTheory.bigEndianDigitEquiv_apply,
    InformationTheory.bigEndianDigit_def, InformationTheory.bigEndianDigit_def]
  ext
  simp only [Fin.val_succ, bitSplitEquiv_snd_val]
  have hm : m.1 < k := m.isLt
  have hexp : k + 1 - 1 - (m.1 + 1) = k - 1 - m.1 := by omega
  rw [hexp]
  have hpow : 2 ^ k = 2 ^ (k - 1 - m.1 + 1) * 2 ^ m.1 := by
    rw [← pow_add]
    congr 1
    omega
  have hlt2k : i.1 = (i.1 / 2 ^ k) * 2 ^ k + i.1 % 2 ^ k := (Nat.div_add_mod' i.1 (2 ^ k)).symm
  conv_lhs => rw [hlt2k]
  have hq : 2 ^ k = 2 * 2 ^ (k - 1 - m.1) * 2 ^ m.1 := by
    calc 2 ^ k = 2 ^ (k - 1 - m.1 + 1) * 2 ^ m.1 := hpow
      _ = (2 * 2 ^ (k - 1 - m.1)) * 2 ^ m.1 := by rw [pow_succ']
  have hmul_div :
      ((i.1 / 2 ^ k) * 2 ^ k + i.1 % 2 ^ k) / 2 ^ (k - 1 - m.1) =
        (i.1 / 2 ^ k) * (2 * 2 ^ m.1) + (i.1 % 2 ^ k) / 2 ^ (k - 1 - m.1) := by
    have hpos : 0 < 2 ^ (k - 1 - m.1) := Nat.two_pow_pos _
    have hsplit : (i.1 / 2 ^ k) * 2 ^ k = 2 ^ (k - 1 - m.1) * ((i.1 / 2 ^ k) * (2 * 2 ^ m.1)) := by
      rw [hq]
      ring
    rw [hsplit, Nat.mul_add_div hpos]
  rw [hmul_div]
  have h2 : (i.1 / 2 ^ k) * (2 * 2 ^ m.1) = 2 * ((i.1 / 2 ^ k) * 2 ^ m.1) := by ring
  rw [h2, Nat.mul_add_mod_self_left]

/-- Identification of the recursive $2^k \times 2^k$ matrix `kronPowFin A k` with `TauCeti`'s
`Matrix.kroneckerPower (Fin k) A` conjugated by `bigEndianFinEquiv k`. -/
theorem kronPowFin_eq_kroneckerPower [CommSemiring F] (A : Matrix (Fin 2) (Fin 2) F) (k : ℕ) :
    kronPowFin A k =
      (A.kroneckerPower (Fin k)).submatrix (bigEndianFinEquiv k) (bigEndianFinEquiv k) := by
  induction k with
  | zero =>
    ext i j
    have hi : i = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl i)
    have hj : j = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl j)
    subst hi hj
    simp [Matrix.kroneckerPower_apply]
  | succ k ih =>
    ext i j
    rw [kronPowFin_succ_apply, ih]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerPower_apply]
    rw [Fin.prod_univ_succ]
    simp only [bigEndianFinEquiv_succ_zero, bigEndianFinEquiv_succ_succ]

/-- Multiplicativity `(A * B)^{\otimes k} = A^{\otimes k} * B^{\otimes k}` of `kronPowFin`. -/
theorem kronPowFin_mul [CommSemiring F] (A B : Matrix (Fin 2) (Fin 2) F) (k : ℕ) :
    kronPowFin (A * B) k = kronPowFin A k * kronPowFin B k := by
  rw [kronPowFin_eq_kroneckerPower, kronPowFin_eq_kroneckerPower, kronPowFin_eq_kroneckerPower,
    Matrix.kroneckerPower_mul]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsum := Equiv.sum_comp (bigEndianFinEquiv k)
    (fun v ↦ A.kroneckerPower (Fin k) (bigEndianFinEquiv k i) v *
      B.kroneckerPower (Fin k) v (bigEndianFinEquiv k j))
  exact hsum.symm

/-- Identity matrix power `kronPowFin 1 k = 1`. -/
@[simp]
theorem kronPowFin_one [CommSemiring F] (k : ℕ) :
    kronPowFin (1 : Matrix (Fin 2) (Fin 2) F) k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext i j
    rw [kronPowFin_succ_apply, ih]
    simp only [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : bitSplitEquiv k i ≠ bitSplitEquiv k j :=
        fun h ↦ hij ((bitSplitEquiv k).injective h)
      have hne' : (bitSplitEquiv k i).1 ≠ (bitSplitEquiv k j).1 ∨
          (bitSplitEquiv k i).2 ≠ (bitSplitEquiv k j).2 := by
        by_contra hcon
        push Not at hcon
        exact hne (Prod.ext hcon.1 hcon.2)
      rcases hne' with h1 | h2
      · simp [hij, h1]
      · simp [hij, h2]

private lemma arikanKernel_mul_inv [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    arikanKernel μ γ δ * arikanKernelInv μ γ δ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, arikanKernel_apply, arikanKernelInv_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  · rw [zero_mul, add_zero, mul_inv_cancel₀ hμ]
  · rw [mul_zero, zero_mul, add_zero]
  · field_simp [hμ, hδ]
    ring
  · rw [mul_zero, zero_add, mul_inv_cancel₀ hδ]

private lemma arikanKernelInv_mul [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    arikanKernelInv μ γ δ * arikanKernel μ γ δ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, arikanKernelInv_apply, arikanKernel_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  · rw [zero_mul, add_zero, inv_mul_cancel₀ hμ]
  · rw [mul_zero, zero_mul, add_zero]
  · field_simp [hμ, hδ]
    ring
  · rw [mul_zero, zero_add, inv_mul_cancel₀ hδ]

/-- Right-inverse identity $\mathbf{G}_2^{\otimes k} (\mathbf{G}_2^{-1})^{\otimes k} = I$. -/
@[simp]
theorem polarGen_mul_polarGenInv [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) :
    polarGen μ γ δ k * polarGenInv μ γ δ k = 1 := by
  rw [polarGen_def, polarGenInv_def, ← kronPowFin_mul, arikanKernel_mul_inv hμ hδ, kronPowFin_one]

/-- Left-inverse identity $(\mathbf{G}_2^{-1})^{\otimes k} \mathbf{G}_2^{\otimes k} = I$. -/
@[simp]
theorem polarGenInv_mul_polarGen [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) :
    polarGenInv μ γ δ k * polarGen μ γ δ k = 1 := by
  rw [polarGen_def, polarGenInv_def, ← kronPowFin_mul, arikanKernelInv_mul hμ hδ, kronPowFin_one]

/-- Invertibility of $\mathbf{G}_2^{\otimes k}$ when $\mu \neq 0$ and $\delta \neq 0$. -/
theorem isUnit_polarGen [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) :
    IsUnit (polarGen μ γ δ k) :=
  ⟨⟨polarGen μ γ δ k, polarGenInv μ γ δ k, polarGen_mul_polarGenInv hμ hδ k,
      polarGenInv_mul_polarGen hμ hδ k⟩, rfl⟩

/-- Explicit matrix inverse $(\mathbf{G}_2^{\otimes k})^{-1} = (\mathbf{G}_2^{-1})^{\otimes k}$. -/
@[simp]
theorem polarGen_inv [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) :
    (polarGen μ γ δ k)⁻¹ = polarGenInv μ γ δ k :=
  Matrix.inv_eq_right_inv (polarGen_mul_polarGenInv hμ hδ k)

private lemma bitSplit_symm_inl (k : ℕ) (i : Fin (2 ^ k)) :
    bitSplitEquiv k ((halfSumEquiv k).symm (.inl i)) = (0, i) := by
  have h1 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inl i))).1 = 0 := by
    ext
    simp only [bitSplitEquiv_fst_val, halfSumEquiv_symm_inl]
    exact Nat.div_eq_of_lt i.isLt
  have h2 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inl i))).2 = i := by
    ext
    simp only [bitSplitEquiv_snd_val, halfSumEquiv_symm_inl]
    exact Nat.mod_eq_of_lt i.isLt
  exact Prod.ext h1 h2

private lemma bitSplit_symm_inr (k : ℕ) (i : Fin (2 ^ k)) :
    bitSplitEquiv k ((halfSumEquiv k).symm (.inr i)) = (1, i) := by
  have h1 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inr i))).1 = 1 := by
    ext
    simp only [bitSplitEquiv_fst_val, halfSumEquiv_symm_inr, Fin.val_one]
    have hmul : 2 ^ k + i.1 = 2 ^ k * 1 + i.1 := by ring
    rw [hmul, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt i.isLt, add_zero]
  have h2 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inr i))).2 = i := by
    ext
    simp only [bitSplitEquiv_snd_val, halfSumEquiv_symm_inr]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
  exact Prod.ext h1 h2

/-- Block-matrix recursion for $\mathbf{G}_2^{\otimes (k + 1)}$ under `halfSumEquiv k`:
`[[μ • G_k, 0], [γ • G_k, δ • G_k]]`. -/
theorem polarGen_submatrix_halfSumEquiv [CommSemiring F] (μ γ δ : F) (k : ℕ) :
    (polarGen μ γ δ (k + 1)).submatrix (halfSumEquiv k).symm (halfSumEquiv k).symm =
      Matrix.fromBlocks (μ • polarGen μ γ δ k) 0 (γ • polarGen μ γ δ k)
        (δ • polarGen μ γ δ k) := by
  ext i j
  rw [Matrix.submatrix_apply, polarGen_def, kronPowFin_succ_apply, ← polarGen_def]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [bitSplit_symm_inl, bitSplit_symm_inl]
      simp
    | inr j =>
      rw [bitSplit_symm_inl, bitSplit_symm_inr]
      simp
  | inr i =>
    cases j with
    | inl j =>
      rw [bitSplit_symm_inr, bitSplit_symm_inl]
      simp
    | inr j =>
      rw [bitSplit_symm_inr, bitSplit_symm_inr]
      simp

end BigEndianAndKronecker

section StructuralLemmas

variable {F : Type*}

private lemma bitSplitEquiv_zero (k : ℕ) : bitSplitEquiv k 0 = (0, 0) := by
  ext <;> simp

private lemma bitSplitEquiv_last (k : ℕ) :
    bitSplitEquiv k ⟨2 ^ (k + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (k + 1)) Nat.one_pos⟩ =
      (1, ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩) := by
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ (k + 1) - 1 = 1 * 2 ^ k + (2 ^ k - 1) := by
    rw [pow_succ']
    omega
  ext
  · simp only [bitSplitEquiv_fst_val, Fin.val_one]
    rw [hpow, mul_comm 1 (2 ^ k), Nat.mul_add_div hkpos,
      Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), add_zero]
  · simp only [bitSplitEquiv_snd_val]
    rw [hpow, one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k)]

/-- Recursive half-split formula for `polarInvFirstCol`. -/
theorem polarInvFirstCol_succ [Field F] (μ γ δ : F) (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    polarInvFirstCol μ γ δ (k + 1) i =
      (if (bitSplitEquiv k i).1 = 0 then μ⁻¹ else -(γ / (μ * δ))) *
        polarInvFirstCol μ γ δ k (bitSplitEquiv k i).2 := by
  rw [polarInvFirstCol_def, polarInvFirstCol_def, polarGenInv_def, polarGenInv_def,
    kronPowFin_succ_apply, bitSplitEquiv_zero]
  have h01 : (bitSplitEquiv k i).1 = 0 ∨ (bitSplitEquiv k i).1 = 1 := by omega
  rcases h01 with h | h <;> simp [h]

/-- Recursive half-split formula for `polarLastRow`. -/
theorem polarLastRow_succ [Zero F] [One F] [Mul F] (μ γ δ : F) (k : ℕ)
    (j : Fin (2 ^ (k + 1))) :
    polarLastRow μ γ δ (k + 1) j =
      (if (bitSplitEquiv k j).1 = 0 then γ else δ) *
        polarLastRow μ γ δ k (bitSplitEquiv k j).2 := by
  rw [polarLastRow_def, polarLastRow_def, polarGen_def, polarGen_def,
    kronPowFin_succ_apply, bitSplitEquiv_last]
  have h01 : (bitSplitEquiv k j).1 = 0 ∨ (bitSplitEquiv k j).1 = 1 := by omega
  rcases h01 with h | h <;> simp [h]

private lemma testBit_bitSplit_top (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    i.1.testBit k = decide ((bitSplitEquiv k i).1.1 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← bitSplitEquiv_fst_val k i]
  have hbi : (bitSplitEquiv k i).1.1 < 2 := (bitSplitEquiv k i).1.isLt
  interval_cases h0 : (bitSplitEquiv k i).1.1 <;> decide

private lemma testBit_bitSplit_low (k : ℕ) (i : Fin (2 ^ (k + 1))) {b : ℕ} (hb : b < k) :
    i.1.testBit b = (bitSplitEquiv k i).2.1.testBit b := by
  have hm : i.1.testBit b = (i.1 % 2 ^ k).testBit b := by
    rw [Nat.testBit_mod_two_pow]
    simp [hb]
  rw [hm, bitSplitEquiv_snd_val]

private lemma bitSplit_popcount (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    i.1.popcount = (bitSplitEquiv k i).1.1 + (bitSplitEquiv k i).2.1.popcount := by
  have hsplit_i : i.1 = (bitSplitEquiv k i).1.1 * 2 ^ k + (bitSplitEquiv k i).2.1 := by
    have hleft : (bitSplitEquiv k).symm (bitSplitEquiv k i) = i := (bitSplitEquiv k).left_inv i
    calc i.1 = ((bitSplitEquiv k).symm (bitSplitEquiv k i)).1 := congrArg Fin.val hleft.symm
      _ = (bitSplitEquiv k i).1.1 * 2 ^ k + (bitSplitEquiv k i).2.1 := bitSplitEquiv_symm_val k _
  have hdisj : ((bitSplitEquiv k i).1.1 * 2 ^ k) &&& (bitSplitEquiv k i).2.1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hb : b < k
    · have hm : ((bitSplitEquiv k i).1.1 * 2 ^ k).testBit b = false := by
        rw [mul_comm, Nat.testBit_two_pow_mul]
        simp [hb]
      rw [hm, Bool.false_and]
    · have hl : (bitSplitEquiv k i).2.1 < 2 ^ b :=
        lt_of_lt_of_le (bitSplitEquiv k i).2.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hl, Bool.and_false]
  have hadd := Nat.popcount_add_eq_iff_land_eq_zero.mpr hdisj
  rw [← hsplit_i] at hadd
  rw [hadd]
  have h1 : (bitSplitEquiv k i).1.1 < 2 := (bitSplitEquiv k i).1.isLt
  interval_cases h0 : (bitSplitEquiv k i).1.1
  · simp
  · simp [Nat.popcount_two_pow]

private lemma bitSplit_submask_iff (k : ℕ) (i j : Fin (2 ^ (k + 1))) :
    j.1 &&& i.1 = j.1 ↔
      ((bitSplitEquiv k j).1.1 ≤ (bitSplitEquiv k i).1.1 ∧
        (bitSplitEquiv k j).2.1 &&& (bitSplitEquiv k i).2.1 = (bitSplitEquiv k j).2.1) := by
  constructor
  · intro h
    constructor
    · have hk := congrArg (fun x ↦ x.testBit k) h
      simp only [Nat.testBit_and, testBit_bitSplit_top] at hk
      have hbi : (bitSplitEquiv k i).1.1 < 2 := (bitSplitEquiv k i).1.isLt
      have hbj : (bitSplitEquiv k j).1.1 < 2 := (bitSplitEquiv k j).1.isLt
      interval_cases hi0 : (bitSplitEquiv k i).1.1 <;>
        interval_cases hj0 : (bitSplitEquiv k j).1.1 <;> simp_all
    · apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < k
      · have hk := congrArg (fun x ↦ x.testBit b) h
        rw [Nat.testBit_and] at hk ⊢
        rw [← testBit_bitSplit_low k j hb, ← testBit_bitSplit_low k i hb]
        exact hk
      · have hbi2 : (bitSplitEquiv k i).2.1 < 2 ^ b :=
          lt_of_lt_of_le (bitSplitEquiv k i).2.isLt (Nat.pow_le_pow_right (by omega) (by omega))
        have hbj2 : (bitSplitEquiv k j).2.1 < 2 ^ b :=
          lt_of_lt_of_le (bitSplitEquiv k j).2.isLt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_and, Nat.testBit_eq_false_of_lt hbj2, Nat.testBit_eq_false_of_lt hbi2,
          Bool.false_and]
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < k
    · have h2b := congrArg (fun x ↦ x.testBit b) h2
      rw [Nat.testBit_and, testBit_bitSplit_low k j hb, testBit_bitSplit_low k i hb]
      simpa [Nat.testBit_and] using h2b
    · by_cases hbk : b = k
      · rw [hbk, Nat.testBit_and, testBit_bitSplit_top, testBit_bitSplit_top]
        have hbi : (bitSplitEquiv k i).1.1 < 2 := (bitSplitEquiv k i).1.isLt
        have hbj : (bitSplitEquiv k j).1.1 < 2 := (bitSplitEquiv k j).1.isLt
        interval_cases hi0 : (bitSplitEquiv k i).1.1 <;>
          interval_cases hj0 : (bitSplitEquiv k j).1.1 <;> simp_all
      · have hle : k + 1 ≤ b := by omega
        have hi_lt : i.1 < 2 ^ b := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) hle)
        have hj_lt : j.1 < 2 ^ b := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) hle)
        rw [Nat.testBit_and, Nat.testBit_eq_false_of_lt hj_lt, Nat.testBit_eq_false_of_lt hi_lt,
          Bool.false_and]

/-- Characterization of nonzero entries of `polarGen μ γ δ k`: entry `(i, j)` is nonzero iff
every bit set in `j` is set in `i` (bitwise `j ≤_bit i`, equivalently `j &&& i = j`), when
`μ, γ, δ ≠ 0`. -/
theorem polarGen_entry_eq [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (k : ℕ) (i j : Fin (2 ^ k)) :
    (polarGen μ γ δ k i j ≠ 0 ↔ j.1 &&& i.1 = j.1) := by
  induction k with
  | zero =>
    have hi : i = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl i)
    have hj : j = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl j)
    subst hi hj
    simp
  | succ k ih =>
    rw [polarGen_def, kronPowFin_succ_apply, ← polarGen_def, bitSplit_submask_iff k i j]
    have ih' := ih (bitSplitEquiv k i).2 (bitSplitEquiv k j).2
    rw [mul_ne_zero_iff, ih']
    rcases h_i : (bitSplitEquiv k i).1 with ⟨vi, hvi⟩
    rcases h_j : (bitSplitEquiv k j).1 with ⟨vj, hvj⟩
    interval_cases vi <;> interval_cases vj
    · simp [hμ]
    · simp
    · simp [hγ]
    · simp [hδ]

/-- Explicit entry formula for column `0` of $\boldsymbol{\mathsf{F}}_2^{\otimes k}$:
`facilitatorGen μ γ k i 0 = (γ / μ) ^ i.1.popcount`. -/
theorem facilitatorGen_col0 [Field F] (μ γ : F) (k : ℕ) (i : Fin (2 ^ k)) :
    facilitatorGen μ γ k i 0 = (γ / μ) ^ i.1.popcount := by
  induction k with
  | zero =>
    have hi : i = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl i)
    subst hi
    simp
  | succ k ih =>
    rw [facilitatorGen_def, kronPowFin_succ_apply, bitSplitEquiv_zero, ← facilitatorGen_def,
      ih (bitSplitEquiv k i).2]
    have hpop := bitSplit_popcount k i
    have hpow_rw : (γ / μ) ^ i.1.popcount =
        (γ / μ) ^ (bitSplitEquiv k i).1.1 * (γ / μ) ^ (bitSplitEquiv k i).2.1.popcount := by
      rw [hpop, pow_add]
    rw [hpow_rw]
    rcases h01 : (bitSplitEquiv k i).1 with ⟨v, hv⟩
    interval_cases v <;> simp

/-- Explicit signed entry formula for $\overline{\mathbf{G}}_2^{\otimes k}$ over any field $F$:
nonzero entries at `(i, j)` satisfy `j.1 &&& i.1 = j.1` and equal
`(-1) ^ j.1.popcount * facilitatorGen μ γ k i 0`. -/
theorem normPolarGen_entry [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0)
    (k : ℕ) (i j : Fin (2 ^ k)) :
    normPolarGen μ γ δ k i j =
      if j.1 &&& i.1 = j.1 then
        (-1 : F) ^ j.1.popcount * facilitatorGen μ γ k i 0
      else 0 := by
  induction k with
  | zero =>
    have hi : i = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl i)
    have hj : j = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl j)
    subst hi hj
    simp [polarInvFirstCol_def, polarGenInv_def]
  | succ k ih =>
    rw [normPolarGen_apply, polarGen_def, kronPowFin_succ_apply, ← polarGen_def,
      polarInvFirstCol_succ, facilitatorGen_col0]
    have hih := ih (bitSplitEquiv k i).2 (bitSplitEquiv k j).2
    rw [normPolarGen_apply, facilitatorGen_col0] at hih
    have hrearr :
        arikanKernel μ γ δ (bitSplitEquiv k i).1 (bitSplitEquiv k j).1 *
            polarGen μ γ δ k (bitSplitEquiv k i).2 (bitSplitEquiv k j).2 *
            ((if (bitSplitEquiv k j).1 = 0 then μ⁻¹ else -(γ / (μ * δ))) *
              polarInvFirstCol μ γ δ k (bitSplitEquiv k j).2) =
          (arikanKernel μ γ δ (bitSplitEquiv k i).1 (bitSplitEquiv k j).1 *
            (if (bitSplitEquiv k j).1 = 0 then μ⁻¹ else -(γ / (μ * δ)))) *
            (polarGen μ γ δ k (bitSplitEquiv k i).2 (bitSplitEquiv k j).2 *
              polarInvFirstCol μ γ δ k (bitSplitEquiv k j).2) := by
      ring
    have hpop_i := bitSplit_popcount k i
    have hpop_j := bitSplit_popcount k j
    have hpow_i : (γ / μ) ^ i.1.popcount =
        (γ / μ) ^ (bitSplitEquiv k i).1.1 * (γ / μ) ^ (bitSplitEquiv k i).2.1.popcount := by
      rw [hpop_i, pow_add]
    have hpow_j : (-1 : F) ^ j.1.popcount =
        (-1 : F) ^ (bitSplitEquiv k j).1.1 * (-1 : F) ^ (bitSplitEquiv k j).2.1.popcount := by
      rw [hpop_j, pow_add]
    rw [hrearr, hih, hpow_i, hpow_j]
    have hbit := bitSplit_submask_iff k i j
    rcases h_i : (bitSplitEquiv k i).1 with ⟨vi, hvi⟩
    rcases h_j : (bitSplitEquiv k j).1 with ⟨vj, hvj⟩
    by_cases hsub : (bitSplitEquiv k j).2.1 &&& (bitSplitEquiv k i).2.1 = (bitSplitEquiv k j).2.1
    · have hbit' : j.1 &&& i.1 = j.1 ↔ vj ≤ vi := by
        rw [hbit, h_i, h_j]
        simp only [hsub, and_true]
      simp only [hsub, ↓reduceIte]
      interval_cases vi <;> interval_cases vj
      · simp [hbit', mul_inv_cancel₀ hμ]
      · simp [hbit']
      · simp [hbit']
        ring
      · simp [hbit']
        field_simp [hμ, hδ]
    · have hbit' : ¬ (j.1 &&& i.1 = j.1) := by
        rw [hbit]
        exact fun ⟨_, h⟩ ↦ hsub h
      simp only [hsub, ↓reduceIte, mul_zero, hbit']

/-- **Lemma 1**: over a field of characteristic $2$ ($q = 2^p$), every
nonzero element in row $i$ of $\overline{\mathbf{G}}_2^{\otimes k}$ equals
$\mathsf{f}_{0, i}^{(k)} = (\gamma/\mu)^{\mathrm{popcount}(i)}$. -/
theorem normPolarGen_eq_facilitatorGen_col0 [Field F] [CharP F 2] {μ γ δ : F}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) (i j : Fin (2 ^ k))
    (hnz : normPolarGen μ γ δ k i j ≠ 0) :
    normPolarGen μ γ δ k i j = facilitatorGen μ γ k i 0 := by
  rw [normPolarGen_entry hμ hδ] at hnz ⊢
  by_cases hbit : j.1 &&& i.1 = j.1
  · simp [hbit, CharTwo.neg_eq]
  · simp [hbit] at hnz

/-- General-field form of Lemma 2:
`Matrix.diagonal (polarInvFirstCol μ γ δ k) *ᵥ polarLastRow μ γ δ k` has entry `j` equal to
`(-1) ^ j.1.popcount * (γ / μ) ^ k`. -/
theorem diagonal_polarInvFirstCol_mulVec_polarLastRow_signed [Field F] {μ γ δ : F}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) (j : Fin (2 ^ k)) :
    (Matrix.diagonal (polarInvFirstCol μ γ δ k) *ᵥ polarLastRow μ γ δ k) j =
      (-1 : F) ^ j.1.popcount * (γ / μ) ^ k := by
  rw [Matrix.mulVec_diagonal]
  have hlast :
      polarInvFirstCol μ γ δ k j * polarLastRow μ γ δ k j =
        normPolarGen μ γ δ k ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ j := by
    rw [normPolarGen_apply, polarLastRow_def]
    ring
  rw [hlast, normPolarGen_entry hμ hδ, facilitatorGen_col0]
  have hbit : j.1 &&& (2 ^ k - 1) = j.1 := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < k
    · have ht : (2 ^ k - 1).testBit b = true := by
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hb
      rw [Nat.testBit_and, ht, Bool.and_true]
    · have hj : j.1 < 2 ^ b := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_and, Nat.testBit_eq_false_of_lt hj, Bool.false_and]
  simp only [hbit, ↓reduceIte, Nat.popcount_two_pow_sub_one]

/-- **Lemma 2**: over a field of characteristic $2$ ($q = 2^p$),
$\mathrm{diag}(\mathbf{g}_0^{(k)^{-1}}) \mathbf{r}_{2^k - 1}^{(k)} =
(\gamma / \mu)^k \mathbf{1}_{2^k \times 1}$. -/
theorem diagonal_polarInvFirstCol_mulVec_polarLastRow [Field F] [CharP F 2] {μ γ δ : F}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) :
    Matrix.diagonal (polarInvFirstCol μ γ δ k) *ᵥ polarLastRow μ γ δ k =
      fun _ ↦ (γ / μ) ^ k := by
  ext j
  rw [diagonal_polarInvFirstCol_mulVec_polarLastRow_signed hμ hδ]
  simp [CharTwo.neg_eq]

private lemma card_filter_submask (k : ℕ) (i : Fin (2 ^ k)) :
    (Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.1 &&& i.1 = j.1).card = 2 ^ i.1.popcount := by
  induction k with
  | zero =>
    have hi : i = ⟨0, by simp⟩ := Fin.ext (fin_one_eq_zero rfl i)
    subst hi
    have hcard : (Finset.univ.filter fun j : Fin (2 ^ 0) ↦ j.1 &&& 0 = j.1).card = 1 := by
      rw [Finset.filter_eq_self.mpr]
      · simp
      · intro j _
        simp
    rw [hcard]
    simp [Nat.popcount_zero]
  | succ k ih =>
    have hsplit :
        (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ j.1 &&& i.1 = j.1).card =
          (Finset.univ.filter fun p : Fin 2 × Fin (2 ^ k) ↦
            p.1.1 ≤ (bitSplitEquiv k i).1.1 ∧ p.2.1 &&& (bitSplitEquiv k i).2.1 = p.2.1).card := by
      refine Finset.card_bij (fun j _ ↦ bitSplitEquiv k j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, (bitSplit_submask_iff k i j).mp hj.2⟩
      · intro a _ b _ hab
        exact (bitSplitEquiv k).injective hab
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨(bitSplitEquiv k).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (bitSplitEquiv k).right_inv p⟩
        rw [bitSplit_submask_iff k i ((bitSplitEquiv k).symm p)]
        simpa using hp.2
    have hprod :
        (Finset.univ.filter fun p : Fin 2 × Fin (2 ^ k) ↦
          p.1.1 ≤ (bitSplitEquiv k i).1.1 ∧ p.2.1 &&& (bitSplitEquiv k i).2.1 = p.2.1) =
          (Finset.univ.filter fun b : Fin 2 ↦ b.1 ≤ (bitSplitEquiv k i).1.1) ×ˢ
            (Finset.univ.filter fun j' : Fin (2 ^ k) ↦
              j'.1 &&& (bitSplitEquiv k i).2.1 = j'.1) := by
      ext ⟨a, b⟩
      simp
    have hpop : i.1.popcount = (bitSplitEquiv k i).1.1 + (bitSplitEquiv k i).2.1.popcount :=
      bitSplit_popcount k i
    have hpow_pop :
        2 ^ i.1.popcount = 2 ^ (bitSplitEquiv k i).1.1 * 2 ^ (bitSplitEquiv k i).2.1.popcount := by
      rw [hpop, pow_add]
    rw [hsplit, hprod, Finset.card_product, ih (bitSplitEquiv k i).2, hpow_pop]
    rcases h01 : (bitSplitEquiv k i).1 with ⟨v, hv⟩
    interval_cases v
    · simp [Finset.filter_eq']
    · have hc : (Finset.univ.filter fun b : Fin 2 ↦ b.1 ≤ 1).card = 2 := by decide
      simp [hc]

/-- **Lemma 3a**: for every row $1 \le i < 2^k$, the number of nonzero
entries in row $i$ of $\mathbf{G}_2^{\otimes k}$ is $2^{\mathrm{popcount}(i)}$, which is even. -/
theorem even_card_filter_polarGen_ne_zero [Field F] [DecidableEq F] {μ γ δ : F}
    (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) {i : Fin (2 ^ k)} (hi : 1 ≤ i.1) :
    Even (Finset.univ.filter fun j : Fin (2 ^ k) ↦ polarGen μ γ δ k i j ≠ 0).card := by
  have hcongr :
      (Finset.univ.filter fun j : Fin (2 ^ k) ↦ polarGen μ γ δ k i j ≠ 0) =
        Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.1 &&& i.1 = j.1 := by
    ext j
    simp [polarGen_entry_eq hμ hγ hδ k i j]
  rw [hcongr, card_filter_submask]
  have hpop : 0 < i.1.popcount := Nat.popcount_pos_iff.mpr hi
  rcases Nat.exists_eq_succ_of_ne_zero hpop.ne' with ⟨m, hm⟩
  rw [hm, pow_succ']
  exact even_two_mul _

/-- **Lemma 3b**: for every row $1 \le i < 2^k$, the number of nonzero
entries in row $i$ of $\overline{\mathbf{G}}_2^{\otimes k}$ is $2^{\mathrm{popcount}(i)}$, which
is even. -/
theorem even_card_filter_normPolarGen_ne_zero [Field F] [DecidableEq F] {μ γ δ : F}
    (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) {i : Fin (2 ^ k)} (hi : 1 ≤ i.1) :
    Even (Finset.univ.filter fun j : Fin (2 ^ k) ↦ normPolarGen μ γ δ k i j ≠ 0).card := by
  have hcongr :
      (Finset.univ.filter fun j : Fin (2 ^ k) ↦ normPolarGen μ γ δ k i j ≠ 0) =
        Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.1 &&& i.1 = j.1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, normPolarGen_entry hμ hδ]
    by_cases hbit : j.1 &&& i.1 = j.1
    · have hf : facilitatorGen μ γ k i 0 ≠ 0 := by
        rw [facilitatorGen_col0]
        exact pow_ne_zero _ (div_ne_zero hγ hμ)
      have hsign : (-1 : F) ^ j.1.popcount ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      simp [hbit, mul_ne_zero hsign hf]
    · simp [hbit]
  rw [hcongr, card_filter_submask]
  have hpop : 0 < i.1.popcount := Nat.popcount_pos_iff.mpr hi
  rcases Nat.exists_eq_succ_of_ne_zero hpop.ne' with ⟨m, hm⟩
  rw [hm, pow_succ']
  exact even_two_mul _

/-- **Lemma 4a**: over any field $F$,
$\tilde{\mathbf{c}}^{(\nu, s)} = \mathrm{diag}(\mathbf{g}_0^{(s)^{-1}}) \mathbf{c}^{(\nu, s)}$. -/
theorem normNodeCodeword_eq_diagonal_mulVec [Field F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F)
    (ν s : ℕ) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) :
    normNodeCodeword μ γ δ u ν s hsn hν =
      Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ nodeCodeword μ γ δ u ν s hsn hν := by
  ext j
  rw [normNodeCodeword_def, nodeCodeword_def, normPolarGen_def, Matrix.mulVec_diagonal]
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_diagonal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- **Lemma 4b**: over a field of characteristic $2$ ($q = 2^p$) with
$\mu, \gamma, \delta \neq 0$,
$\mathbf{c}^{(\nu, s)} = \gamma^{-s} \mu^s \mathrm{diag}(\mathbf{r}_{N_s - 1}^{(s)})
\tilde{\mathbf{c}}^{(\nu, s)}$. -/
theorem nodeCodeword_eq_smul_diagonal_normNodeCodeword [Field F] [CharP F 2] {n : ℕ}
    {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (u : Fin (2 ^ n) → F)
    (ν s : ℕ) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) :
    nodeCodeword μ γ δ u ν s hsn hν =
      (γ⁻¹ ^ s * μ ^ s) •
        (Matrix.diagonal (polarLastRow μ γ δ s) *ᵥ normNodeCodeword μ γ δ u ν s hsn hν) := by
  ext j
  rw [normNodeCodeword_eq_diagonal_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  have hdiag := congrFun (diagonal_polarInvFirstCol_mulVec_polarLastRow (γ := γ) hμ hδ s) j
  rw [Matrix.mulVec_diagonal] at hdiag
  have hprod : (γ⁻¹ ^ s * μ ^ s) * (polarLastRow μ γ δ s j * polarInvFirstCol μ γ δ s j) = 1 := by
    have hcomm : polarLastRow μ γ δ s j * polarInvFirstCol μ γ δ s j =
        polarInvFirstCol μ γ δ s j * polarLastRow μ γ δ s j := mul_comm _ _
    rw [hcomm, hdiag, div_pow, inv_pow]
    field_simp [hμ, hγ]
  calc nodeCodeword μ γ δ u ν s hsn hν j
      = 1 * nodeCodeword μ γ δ u ν s hsn hν j := (one_mul _).symm
    _ = ((γ⁻¹ ^ s * μ ^ s) * (polarLastRow μ γ δ s j * polarInvFirstCol μ γ δ s j)) *
          nodeCodeword μ γ δ u ν s hsn hν j := by rw [hprod]
    _ = (γ⁻¹ ^ s * μ ^ s) * (polarLastRow μ γ δ s j *
          (polarInvFirstCol μ γ δ s j * nodeCodeword μ γ δ u ν s hsn hν j)) := by ring

end StructuralLemmas

section ConcreteExamples

/-- **Example 1** (`NBPC_fastSCDec.tex` L165–193): multiplicative and additive LLR permutation
matrices over $\mathbb{GF}(4)$ (`F` with `Nat.card F = 4`, `ω^2 + ω + 1 = 0`) indexed via
`TauCeti.finFourEquiv`. Note that for active pushforward `(permMul ω l) θ = l (ω⁻¹ * θ)`, the
matrix `permMulMatrix ω` maps `[ℓ₀, ℓ₁, ℓ₂, ℓ₃]` to `[ℓ₀, ℓ₃, ℓ₁, ℓ₂]` (`permMulMatrix ω⁻¹`
produces `[ℓ₀, ℓ₂, ℓ₃, ℓ₁]` printed in Example 1). -/
theorem gf4_example_permMul {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (l : F → ℝ) :
    (fun i : Fin 4 ↦ permMul ω l (TauCeti.finFourEquiv hF hω i)) =
      ![l (TauCeti.finFourEquiv hF hω 0), l (TauCeti.finFourEquiv hF hω 3),
        l (TauCeti.finFourEquiv hF hω 1), l (TauCeti.finFourEquiv hF hω 2)] ∧
    (fun i : Fin 4 ↦ permMul ω⁻¹ l (TauCeti.finFourEquiv hF hω i)) =
      ![l (TauCeti.finFourEquiv hF hω 0), l (TauCeti.finFourEquiv hF hω 2),
        l (TauCeti.finFourEquiv hF hω 3), l (TauCeti.finFourEquiv hF hω 1)] := by
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hmul : ω * ω ^ 2 = 1 := by
    calc ω * ω ^ 2 = ω ^ 3 := by ring
      _ = 1 := hω3
  have hmul2 : ω ^ 2 * ω = 1 := by
    calc ω ^ 2 * ω = ω ^ 3 := by ring
      _ = 1 := hω3
  have hmul4 : ω ^ 2 * ω ^ 2 = ω := by
    calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
      _ = 1 * ω := by rw [hω3]
      _ = ω := one_mul ω
  have hinv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right hmul
  have hinv2 : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right hmul2
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [permMul_apply, TauCeti.finFourEquiv_apply, hinv, hinv2, hmul, hmul2, hmul4, ← sq]

/-- **Example 1** (`NBPC_fastSCDec.tex` L165–193): additive LLR permutation `permAdd 1 l` over
$\mathbb{GF}(4)$ swaps `(0, 1)` and `(ω, ω^2)`, sending `[ℓ₀, ℓ₁, ℓ₂, ℓ₃]` to
`[ℓ₁, ℓ₀, ℓ₃, ℓ₂]`. -/
theorem gf4_example_permAdd {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (l : F → ℝ) :
    (fun i : Fin 4 ↦ permAdd (1 : F) l (TauCeti.finFourEquiv hF hω i)) =
      ![l (TauCeti.finFourEquiv hF hω 1), l (TauCeti.finFourEquiv hF hω 0),
        l (TauCeti.finFourEquiv hF hω 3), l (TauCeti.finFourEquiv hF hω 2)] := by
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
  have hadd : (1 : F) + 1 = 0 := by
    calc (1 : F) + 1 = 2 := by ring
      _ = 0 := h2
  have hneg : -(1 : F) = 1 := (eq_neg_of_add_eq_zero_right hadd).symm
  have h0m1 : (0 : F) - 1 = 1 := by
    calc (0 : F) - 1 = ((1 : F) + 1) - 1 := by rw [hadd]
      _ = 1 := by ring
  have hwm1 : ω - 1 = ω ^ 2 := by
    calc ω - 1 = ω + 1 := by rw [sub_eq_add_neg, hneg]
      _ = ω + 1 + (ω ^ 2 + ω + 1) := by rw [hω, add_zero]
      _ = ω ^ 2 + ((1 : F) + 1) * (ω + 1) := by ring
      _ = ω ^ 2 := by rw [hadd, zero_mul, add_zero]
  have hw2m1 : ω ^ 2 - 1 = ω := by
    have hww : ω + ω = 0 := by
      calc ω + ω = (2 : F) * ω := by ring
        _ = 0 := by rw [h2, zero_mul]
    calc ω ^ 2 - 1 = ω ^ 2 + 1 := by rw [sub_eq_add_neg, hneg]
      _ = ω ^ 2 + 1 + (ω + ω) := by rw [hww, add_zero]
      _ = (ω ^ 2 + ω + 1) + ω := by ring
      _ = ω := by rw [hω, zero_add]
  ext i
  fin_cases i
  · simp [permAdd_apply, TauCeti.finFourEquiv_apply, h0m1]
  · simp [permAdd_apply, TauCeti.finFourEquiv_apply]
  · simp [permAdd_apply, TauCeti.finFourEquiv_apply, hwm1]
  · simp [permAdd_apply, TauCeti.finFourEquiv_apply, hw2m1]

/-- **Example 2** (`NBPC_fastSCDec.tex` L304–329): explicit $4 \times 4$ normalized generator
matrix $\overline{\mathbf{G}}_2^{\otimes 2}$ over characteristic-$2$ fields matches
`[[1, 0, 0, 0], [γ/μ, γ/μ, 0, 0], [γ/μ, 0, γ/μ, 0], [(γ/μ)^2, (γ/μ)^2, (γ/μ)^2, (γ/μ)^2]]`. -/
theorem example2_normPolarGen_two {F : Type*} [Field F] [CharP F 2] {μ γ δ : F}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    normPolarGen μ γ δ 2 =
      Matrix.of
        ![![1, 0, 0, 0],
          ![γ / μ, γ / μ, 0, 0],
          ![γ / μ, 0, γ / μ, 0],
          ![(γ / μ) ^ 2, (γ / μ) ^ 2, (γ / μ) ^ 2, (γ / μ) ^ 2]] := by
  have hpop2 : Nat.popcount 2 = 1 := by
    simpa [Nat.popcount_two_mul_add_one] using (Nat.popcount_two_pow 1)
  have hpop3 : Nat.popcount 3 = 2 := by
    simpa using Nat.popcount_two_pow_sub_one 2
  ext i j
  rw [normPolarGen_entry hμ hδ, facilitatorGen_col0]
  simp only [CharTwo.neg_eq, one_pow, one_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Nat.popcount_zero, Nat.popcount_one, hpop2, hpop3]

end ConcreteExamples

end Papers.arxiv_2401_07433
