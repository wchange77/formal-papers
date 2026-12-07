module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10808.SubchannelSplitting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_10808.LayerVectors

/-!
# Recursive DBI Subchannel Evolution (Lemma 1) and Rightmost-Phase Boundary LLRs

This module formalizes Lemma 1 and the rightmost-phase boundary LLR
recurrences from Section 3 and the Appendix of Mikhail Chernikov
and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`).

## Main declarations

* `Papers.arxiv_2601_10808.evenPrefOddLen`, `Papers.arxiv_2601_10808.oddPrefOddLen`:
  odd-length (`2 * i - 1`) induced half-prefixes.
* `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_sub_one_of_swap`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_of_swap`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_add_one_of_swap` (Lemma 1(i)).
* `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_sub_one_of_add`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_of_add`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_add_one_of_add` (Lemma 1(ii)).
* `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_sub_one_of_ori`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_of_ori_not_prev_swap`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_of_ori_prev_swap`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_add_one_of_ori_not_prev_swap`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_two_mul_add_one_of_ori_prev_swap`
  (Lemma 1(iii)--(vi)).
* `Papers.arxiv_2601_10808.approxDBISubchannel_last_eq`,
  `Papers.arxiv_2601_10808.approxBitLLR_two_pow_sub_one_eq`,
  `Papers.arxiv_2601_10808.approxBitLLR_two_pow_eq` (rightmost boundary $i = 2^k$).

## Source correspondence

* Section 3.1, Lemma 1 (`\label{lm:approx-channels}`, cases `(i)`--`(vi)`):
  all recursive `approxDBISubchannel` identities. Cases `(v)`--`(vi)` (`abs-decoding.tex:L418-425`)
  are stated with the sharp side condition $2(i - 1) \notin \mathcal{I}_A^{(m)}$ (and
  $2i \notin \mathcal{I}^{(m)}$ in case `(v)`); see `lemma1_erratum_counterexample_add_prev` in
  `DBILLRRecursion.lean` and `Papers/arxiv_2601_10808/README.md` (`## Formalization Notes`).
* Section 3.3 (`\label{subsect:unused-llrs}`, boundary phase $i = 2^\lambda$):
  `approxDBISubchannel_last_eq`, `approxBitLLR_two_pow_sub_one_eq`, `approxBitLLR_two_pow_eq`.
* Appendix: proofs of Lemma 1.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Prefix extraction for odd-length prefixes (`2 * i - 1`) -/

/-- Canonical even-half prefix of length `i - 1` induced by an odd-length prefix
`uPref : Fin (2 * i - 1) → ZMod 2` (`1 ≤ i ≤ 2 ^ k`) across `absStepMatrix layers k`. -/
def evenPrefOddLen (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (uPref : Fin (2 * i - 1) → ZMod 2) : Fin (i - 1) → ZMod 2 :=
  prefixOf i (by omega)
    (evenHalf (concatVec (2 * i - 1) (by rw [Nat.pow_succ]; omega) uPref 0 ᵥ*
      absStepMatrix layers k))

/-- Canonical odd-half prefix of length `i - 1` induced by an odd-length prefix
`uPref : Fin (2 * i - 1) → ZMod 2` (`1 ≤ i ≤ 2 ^ k`) across `absStepMatrix layers k`. -/
def oddPrefOddLen (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (uPref : Fin (2 * i - 1) → ZMod 2) : Fin (i - 1) → ZMod 2 :=
  prefixOf i (by omega)
    (oddHalf (concatVec (2 * i - 1) (by rw [Nat.pow_succ]; omega) uPref 0 ᵥ*
      absStepMatrix layers k))

/-- Definitional unfolding of `evenPrefOddLen`. -/
theorem evenPrefOddLen_def (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (uPref : Fin (2 * i - 1) → ZMod 2) :
    evenPrefOddLen layers hi1 hi2 uPref =
      prefixOf i (by omega)
        (evenHalf (concatVec (2 * i - 1) (by rw [Nat.pow_succ]; omega) uPref 0 ᵥ*
          absStepMatrix layers k)) := by rfl

/-- Definitional unfolding of `oddPrefOddLen`. -/
theorem oddPrefOddLen_def (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (uPref : Fin (2 * i - 1) → ZMod 2) :
    oddPrefOddLen layers hi1 hi2 uPref =
      prefixOf i (by omega)
        (oddHalf (concatVec (2 * i - 1) (by rw [Nat.pow_succ]; omega) uPref 0 ᵥ*
          absStepMatrix layers k)) := by rfl

private theorem prefixOf_halves_absStepMatrix_congr (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    {u₁ u₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hu : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * i - 1 → u₁ j = u₂ j) :
    prefixOf i (by omega) (evenHalf (u₁ ᵥ* absStepMatrix layers k)) =
      prefixOf i (by omega) (evenHalf (u₂ ᵥ* absStepMatrix layers k)) ∧
    prefixOf i (by omega) (oddHalf (u₁ ᵥ* absStepMatrix layers k)) =
      prefixOf i (by omega) (oddHalf (u₂ ᵥ* absStepMatrix layers k)) := by
  refine ⟨?_, ?_⟩
  · ext r; rw [prefixOf_apply, prefixOf_apply]
    have hr_eq : (⟨r.val, by omega⟩ : Fin (2 ^ k)) = ⟨(r.val + 1) - 1, by omega⟩ := rfl
    rw [hr_eq, evenHalf_absStepMatrix_apply layers k u₁ (r.val + 1) (by omega) (by omega),
      evenHalf_absStepMatrix_apply layers k u₂ (r.val + 1) (by omega) (by omega)]
    have h2j : 2 * (r.val + 1) < 2 * i - 1 := by omega
    have hr := r.isLt
    split_ifs with hs ha hsp
    · rw [hu _ (by dsimp only; omega), hu _ (by dsimp only; omega)]
    · rw [hu _ (by dsimp only; omega), hu _ (by dsimp only; omega),
        hu _ (by dsimp only; omega)]
    · rw [hu _ (by dsimp only; omega), hu _ (by dsimp only; omega)]
    · rw [hu _ (by dsimp only; omega), hu _ (by dsimp only; omega)]
  · ext r; rw [prefixOf_apply, prefixOf_apply]
    have hr_eq : (⟨r.val, by omega⟩ : Fin (2 ^ k)) = ⟨(r.val + 1) - 1, by omega⟩ := rfl
    rw [hr_eq, oddHalf_absStepMatrix_apply layers k u₁ (r.val + 1) (by omega) (by omega),
      oddHalf_absStepMatrix_apply layers k u₂ (r.val + 1) (by omega) (by omega)]
    have h2j : 2 * (r.val + 1) < 2 * i - 1 := by omega
    have hr := r.isLt
    split_ifs with hs ha
    · rw [hu _ (by dsimp only; omega)]
    · rw [hu _ (by dsimp only; omega), hu _ (by dsimp only; omega)]
    · rw [hu _ (by dsimp only; omega)]

private theorem prefixOf_halves_spliceTwo_oddLen (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    let u0 := spliceTwo (by omega : 1 ≤ 2 * i) (by rw [Nat.pow_succ]; omega) uPref a b 0
    prefixOf i (by omega) (evenHalf (u0 ᵥ* absStepMatrix layers k)) =
      evenPrefOddLen layers hi1 hi2.le uPref ∧
    prefixOf i (by omega) (oddHalf (u0 ᵥ* absStepMatrix layers k)) =
      oddPrefOddLen layers hi1 hi2.le uPref :=
  prefixOf_halves_absStepMatrix_congr layers hi1 hi2.le fun j hj ↦ by
    rw [spliceTwo_lt _ _ _ _ _ _ j hj, concatVec_lt _ _ _ _ j hj]

private theorem prefixOf_halves_spliceTwo_evenAppend_oddLen
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (uPref : Fin (2 * i - 1) → ZMod 2) (a b c : ZMod 2) :
    let u0 := spliceTwo (by omega : 1 ≤ 2 * i + 1) (by rw [Nat.pow_succ]; omega)
      (appendBit uPref a ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) b c 0
    prefixOf i (by omega) (evenHalf (u0 ᵥ* absStepMatrix layers k)) =
      evenPrefOddLen layers hi1 hi2.le uPref ∧
    prefixOf i (by omega) (oddHalf (u0 ᵥ* absStepMatrix layers k)) =
      oddPrefOddLen layers hi1 hi2.le uPref :=
  prefixOf_halves_absStepMatrix_congr layers hi1 hi2.le fun j hj ↦ by
    rw [spliceTwo_lt _ _ _ _ _ _ j (by omega), concatVec_lt _ _ _ _ j hj]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
    exact appendBit_lt uPref a ⟨j.val, by omega⟩ hj

private theorem prefixOf_halves_spliceTwo_succ_oddLen (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    let u0 := spliceTwo (by omega : 1 ≤ 2 * i + 1) (by rw [Nat.pow_succ]; omega) uPref a b 0
    prefixOf i (by omega) (evenHalf (u0 ᵥ* absStepMatrix layers k)) =
      evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref) ∧
    prefixOf i (by omega) (oddHalf (u0 ᵥ* absStepMatrix layers k)) =
      oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref) :=
  prefixOf_halves_absStepMatrix_congr layers hi1 hi2.le fun j hj ↦ by
    rw [spliceTwo_lt _ _ _ _ _ _ j (by omega), concatVec_lt _ _ _ _ j hj, cutPrefix_apply]

private theorem prefOddLen_appendBit_eq_stepPrefix (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * i - 2) → ZMod 2) (a : ZMod 2) :
    let uPref' : Fin (2 * i - 1) → ZMod 2 :=
      appendBit uPref a ∘ finCongr (by omega : 2 * i - 1 = (2 * i - 2) + 1)
    let uPrefCut : Fin (2 * (i - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)
    evenPrefOddLen layers hi1 hi2.le uPref' =
      stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut ∧
    oddPrefOddLen layers hi1 hi2.le uPref' =
      stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut := by
  have hu : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * (i - 1) →
      concatVec (2 * i - 1) (by rw [Nat.pow_succ]; omega)
        (appendBit uPref a ∘ finCongr (by omega : 2 * i - 1 = (2 * i - 2) + 1)) 0 j =
      concatVec (2 * (i - 1)) (by rw [Nat.pow_succ]; omega)
        (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)) 0 j := by
    intro j hj
    have h2i : 2 * (i - 1) + 1 = 2 * i - 1 := by omega
    rw [concatVec_lt _ _ _ _ j (by rw [← h2i]; omega), concatVec_lt _ _ _ _ j hj]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
    exact appendBit_lt uPref a ⟨j.val, by omega⟩ (by dsimp only; omega)
  refine ⟨?_, ?_⟩
  · ext r; rw [evenPrefOddLen_def, stepEvenPrefix_def, prefixOf_apply, cutPrefix_apply]
    exact (absStepMatrix_preserves_prefix layers hprev hu).1 ⟨r.val, by omega⟩ r.isLt
  · ext r; rw [oddPrefOddLen_def, stepOddPrefix_def, prefixOf_apply, cutPrefix_apply]
    exact (absStepMatrix_preserves_prefix layers hprev hu).2 ⟨r.val, by omega⟩ r.isLt

private theorem prefixOf_halves_spliceTwo_pred_eq_stepPrefix
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * i - 2) → ZMod 2) (a b : ZMod 2) :
    let u0 := spliceTwo (by omega : 1 ≤ 2 * i - 1) (by rw [Nat.pow_succ]; omega) uPref a b 0
    let uPrefCut : Fin (2 * (i - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)
    prefixOf i (by omega) (evenHalf (u0 ᵥ* absStepMatrix layers k)) =
      stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut ∧
    prefixOf i (by omega) (oddHalf (u0 ᵥ* absStepMatrix layers k)) =
      stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut := by
  have hu : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * (i - 1) →
      spliceTwo (by omega : 1 ≤ 2 * i - 1) (by rw [Nat.pow_succ]; omega) uPref a b 0 j =
      concatVec (2 * (i - 1)) (by rw [Nat.pow_succ]; omega)
        (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)) 0 j := by
    intro j hj; rw [spliceTwo_lt _ _ _ _ _ _ j (by omega), concatVec_lt _ _ _ _ j hj]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  refine ⟨?_, ?_⟩
  · ext r; rw [stepEvenPrefix_def, prefixOf_apply, cutPrefix_apply]
    exact (absStepMatrix_preserves_prefix layers hprev hu).1 ⟨r.val, by omega⟩ r.isLt
  · ext r; rw [stepOddPrefix_def, prefixOf_apply, cutPrefix_apply]
    exact (absStepMatrix_preserves_prefix layers hprev hu).2 ⟨r.val, by omega⟩ r.isLt

private theorem appendBit_pred_last {i : ℕ} (hi1 : 1 ≤ i)
    (uPref : Fin (2 * i - 2) → ZMod 2) (a : ZMod 2) :
    (appendBit uPref a ∘ finCongr (by omega : 2 * i - 1 = (2 * i - 2) + 1))
      ⟨2 * i - 2, by omega⟩ = a := by
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  have hidx : (⟨2 * i - 2, by omega⟩ : Fin ((2 * i - 2) + 1)) =
      ⟨2 * i - 2, Nat.lt_succ_self _⟩ := rfl
  rw [hidx, appendBit_last]

private theorem not_mem_allSet_of_adj {m a b : ℕ} (L : ABSLayerSpec m) (ha : a ∈ L.allSet)
    (hab : a ≠ b) (hclose : a < b + 4 ∧ b < a + 4) : b ∉ L.allSet := by
  intro hb; rcases L.sep_four ha hb hab with h | h <;> omega

private theorem prev_and_next_not_mem_allSet {k i : ℕ} (L : ABSLayerSpec (k + 1))
    (hcurr : 2 * i ∈ L.allSet) :
    2 * (i - 1) ∉ L.allSet ∧ 2 * (i + 1) ∉ L.allSet := by
  obtain ⟨h1, _, _⟩ := L.allSet_bounds_even hcurr
  exact ⟨not_mem_allSet_of_adj L hcurr (by omega) (by omega),
    not_mem_allSet_of_adj L hcurr (by omega) (by omega)⟩

private theorem curr_and_prev2_not_mem_allSet {k i : ℕ} (L : ABSLayerSpec (k + 1))
    (hprev : 2 * (i - 1) ∈ L.swapSet) :
    2 ≤ i ∧ 2 * i ∉ L.allSet := by
  have hall : 2 * (i - 1) ∈ L.allSet := L.mem_allSet.mpr (Or.inl hprev)
  obtain ⟨h1, _, r, hr⟩ := L.allSet_bounds_even hall
  exact ⟨by omega, not_mem_allSet_of_adj L hall (by omega) (by omega)⟩

private theorem halves_at_succ_of_ori_pair (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi2 : i < 2 ^ k) (hcurr_swap : 2 * i ∉ (layers (k + 1)).swapSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    evenHalf (u ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ =
      u ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ + u ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ ∧
    oddHalf (u ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ =
      u ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := by
  rw [absStepMatrix_def]
  have h1 : 2 * (i + 1) ∉ (layers (k + 1)).swapSet :=
    fun h ↦ hnext ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  have h2 : 2 * (i + 1) ∉ (layers (k + 1)).addSet :=
    fun h ↦ hnext ((layers (k + 1)).mem_allSet.mpr (Or.inr h))
  have h3 : 2 * ((i + 1) - 1) ∉ (layers (k + 1)).swapSet := by simpa using hcurr_swap
  have hi_eq : (⟨i, hi2⟩ : Fin (2 ^ k)) = ⟨(i + 1) - 1, by omega⟩ := rfl
  have h := vecMul_preTransform_mul_one_kronecker_arikan (layers (k + 1)) u (i + 1) (by omega) hi2
  rw [hi_eq, evenHalf_apply_mk _ _ (by rw [Nat.pow_succ]; omega),
    oddHalf_apply_mk _ _ (by rw [Nat.pow_succ]; omega)]
  simp only [h1, h2, h3, ↓reduceDIte] at h
  have hidx : (⟨2 * ((i + 1) - 1), by omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp)
  rw [hidx] at h; exact ⟨h.1, h.2⟩

private theorem halves_at_succ_of_swap_pair (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi2 : i < 2 ^ k) (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    evenHalf (u ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ =
      u ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ + u ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ ∧
    oddHalf (u ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ =
      u ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := by
  rw [absStepMatrix_def]
  have h1 : 2 * (i + 1) ∉ (layers (k + 1)).swapSet :=
    fun h ↦ hnext ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  have h2 : 2 * (i + 1) ∉ (layers (k + 1)).addSet :=
    fun h ↦ hnext ((layers (k + 1)).mem_allSet.mpr (Or.inr h))
  have hsp' : 2 * ((i + 1) - 1) ∈ (layers (k + 1)).swapSet := by simpa using hswap
  have hi_eq : (⟨i, hi2⟩ : Fin (2 ^ k)) = ⟨(i + 1) - 1, by omega⟩ := rfl
  have h := vecMul_preTransform_mul_one_kronecker_arikan (layers (k + 1)) u (i + 1) (by omega) hi2
  rw [hi_eq, evenHalf_apply_mk _ _ (by rw [Nat.pow_succ]; omega),
    oddHalf_apply_mk _ _ (by rw [Nat.pow_succ]; omega)]
  simp only [h1, h2, hsp', ↓reduceDIte] at h
  have hidx : (⟨2 * ((i + 1) - 1) - 1, by
      have hb := (layers (k + 1)).swap_mem_bounds (2 * ((i + 1) - 1)) hsp'; omega⟩ :
      Fin (2 ^ (k + 1))) = ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp)
  rw [hidx] at h; exact ⟨h.1, h.2⟩

private theorem max_mul_max_eq_dbiOriA {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    max a₀ a₁ * max b₀ b₁ = max (max (a₀ * b₀) (a₁ * b₁)) (max (a₁ * b₀) (a₀ * b₁)) := by
  rcases le_total a₀ a₁ with ha | ha <;> rcases le_total b₀ b₁ with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_right (mul_le_mul ha hb hb₀ ha₁),
      max_eq_left (max_le (mul_le_mul_of_nonneg_left hb ha₁) (mul_le_mul_of_nonneg_right ha hb₁))]
  · rw [max_eq_right ha, max_eq_left hb,
      max_eq_left (mul_le_mul ha hb hb₁ ha₁),
      max_eq_right (max_le (mul_le_mul_of_nonneg_right ha hb₀) (mul_le_mul_of_nonneg_left hb ha₁))]
  · rw [max_eq_left ha, max_eq_right hb,
      max_eq_right (mul_le_mul ha hb hb₀ ha₀),
      max_eq_right (max_le (mul_le_mul_of_nonneg_left hb ha₀) (mul_le_mul_of_nonneg_right ha hb₁))]
  · rw [max_eq_left ha, max_eq_left hb,
      max_eq_left (mul_le_mul ha hb hb₁ ha₀),
      max_eq_left (max_le (mul_le_mul_of_nonneg_right ha hb₀) (mul_le_mul_of_nonneg_left hb ha₀))]

private theorem approxDBISubchannel_nonneg {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i < 2 ^ m) (ab : ZMod 2 × ZMod 2)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    0 ≤ approxDBISubchannel layers m W i hi1 hi2 ab out := by
  rw [approxDBISubchannel_def]
  refine le_trans ?_
    (Finset.le_sup'
      (fun uTail ↦ absBlockProb layers m W out.1 (spliceTwo hi1 hi2 out.2 ab.1 ab.2 uTail))
      (Finset.mem_univ default))
  rw [absBlockProb_def]; exact Finset.prod_nonneg fun j _ ↦ hW _ _

/-! ### Lemma 1, Case (i): `2 * i ∈ (layers (k + 1)).swapSet` -/

private theorem halves_at_curr_of_swap (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    evenHalf (u ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      u ⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩ +
      u ⟨2 * i, ((layers (k + 1)).swap_mem_bounds (2 * i) hswap).2⟩ ∧
    oddHalf (u ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      u ⟨2 * i, ((layers (k + 1)).swap_mem_bounds (2 * i) hswap).2⟩ := by
  refine ⟨?_, ?_⟩
  · rw [evenHalf_absStepMatrix_apply layers k u i hi1 hi2]; simp only [hswap, ↓reduceDIte]
  · rw [oddHalf_absStepMatrix_apply layers k u i hi1 hi2]; simp only [hswap, ↓reduceDIte]

/-- Lemma 1, case `(i)`, phase `2 * i`:
when $2i \in \mathcal{I}_S^{(k+1)}$,
$\tilde{V}_{2i}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\blacklozenge}}$. -/
theorem approxDBISubchannel_two_mul_of_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiSwpB (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le uPref),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le uPref),
         uPref ⟨2 * i - 2, by omega⟩) := by
  have hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet :=
    (prev_and_next_not_mem_allSet (layers (k + 1))
      ((layers (k + 1)).mem_allSet.mpr (Or.inl hswap))).2
  rw [approxDBISubchannel_sup_split_even_of_not_next layers hi1 hi2 hnext hW y uPref a b]
  let u0 := fun c : ZMod 2 ↦
    spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1) (by omega) (by rw [Nat.pow_succ]; omega)
      (appendBit uPref a ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) b c 0
  have hidx_fst : (⟨2 * i, ((layers (k + 1)).swap_mem_bounds (2 * i) hswap).2⟩ :
      Fin (2 ^ (k + 1))) = ⟨(2 * i + 1) - 1, by omega⟩ := Fin.ext (by simp)
  have hidx_prev : (⟨(⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))).val,
      by dsimp only; omega⟩ : Fin (2 * i - 1)) = ⟨2 * i - 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hcur : ∀ c, evenHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      uPref ⟨2 * i - 2, by omega⟩ + b ∧
      oddHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ = b := fun c ↦ by
    have h := halves_at_curr_of_swap layers hi1 hi2.le hswap (u0 c)
    dsimp only [u0] at h
    rw [hidx_fst, spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega), spliceTwo_fst] at h
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk] at h
    rw [appendBit_lt _ _ _ (by simp; omega), hidx_prev] at h
    exact h
  have hsucc : ∀ c, evenHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ = a + c ∧
      oddHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ = c := fun c ↦ by
    have h := halves_at_succ_of_swap_pair layers hi2 hswap hnext (u0 c)
    dsimp only [u0] at h
    rw [spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega), spliceTwo_snd] at h
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk] at h
    have hlast : (⟨2 * i - 1, by omega⟩ : Fin ((2 * i - 1) + 1)) =
        ⟨2 * i - 1, Nat.lt_succ_self _⟩ := rfl
    rw [hlast, appendBit_last] at h
    exact h
  have hp0 := prefixOf_halves_spliceTwo_evenAppend_oddLen layers hi1 hi2 uPref a b 0
  have hp1 := prefixOf_halves_spliceTwo_evenAppend_oddLen layers hi1 hi2 uPref a b 1
  change max _ _ = _
  rw [(hcur 0).1, (hcur 1).1, (hcur 0).2, (hcur 1).2,
    (hsucc 0).1, (hsucc 1).1, (hsucc 0).2, (hsucc 1).2,
    hp0.1, hp0.2, hp1.1, hp1.2, add_zero, dbiSwpB_apply]

/-- Lemma 1, case `(i)`, phase `2 * i - 1`:
when $2i \in \mathcal{I}_S^{(k+1)}$,
$\tilde{V}_{2i-1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\blacktriangledown}}$. -/
theorem approxDBISubchannel_two_mul_sub_one_of_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (a b : ZMod 2) :
    let uPrefCut : Fin (2 * (i - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)
    approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiSwpA (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut)) := by
  have hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet :=
    (prev_and_next_not_mem_allSet (layers (k + 1))
      ((layers (k + 1)).mem_allSet.mpr (Or.inl hswap))).1
  rw [approxDBISubchannel_sup_split_odd_of_not_next layers hi1 hi2 W y uPref a b]
  dsimp only
  rw [approxDBISubchannel_two_mul_of_swap layers hi1 hi2 hswap hW y _ b 0,
    approxDBISubchannel_two_mul_of_swap layers hi1 hi2 hswap hW y _ b 1,
    (prefOddLen_appendBit_eq_stepPrefix layers hi1 hi2 hprev uPref a).1,
    (prefOddLen_appendBit_eq_stepPrefix layers hi1 hi2 hprev uPref a).2,
    appendBit_pred_last hi1, ← dbiSwpA_eq_max_dbiSwpB]

/-- Lemma 1, case `(i)`, phase `2 * i + 1`:
when $2i \in \mathcal{I}_S^{(k+1)}$,
$\tilde{V}_{2i+1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\blacktriangle}}$. -/
theorem approxDBISubchannel_two_mul_add_one_of_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i + 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiSwpC (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         uPref ⟨2 * i - 2, by omega⟩, uPref ⟨2 * i - 1, by omega⟩) := by
  have hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet :=
    (prev_and_next_not_mem_allSet (layers (k + 1))
      ((layers (k + 1)).mem_allSet.mpr (Or.inl hswap))).2
  rw [approxDBISubchannel_sup_split layers hi1 hi2 hnext hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hidx_fst : (⟨2 * i, ((layers (k + 1)).swap_mem_bounds (2 * i) hswap).2⟩ :
      Fin (2 ^ (k + 1))) = ⟨(2 * i + 1) - 1, by omega⟩ := Fin.ext (by simp)
  have hcur := halves_at_curr_of_swap layers hi1 hi2.le hswap u0
  dsimp only [u0] at hcur
  rw [hidx_fst, spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega), spliceTwo_fst] at hcur
  have hsucc := halves_at_succ_of_swap_pair layers hi2 hswap hnext u0
  dsimp only [u0] at hsucc
  rw [spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega), spliceTwo_snd] at hsucc
  have hp := prefixOf_halves_spliceTwo_succ_oddLen layers hi1 hi2 uPref a b
  have hidx0 : (⟨2 * (i - 1), by omega⟩ : Fin (2 * i)) = ⟨2 * i - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * i - 1, by omega⟩ : Fin (2 * i)) = ⟨2 * i - 1, by omega⟩ := rfl
  change approxDBISubchannel layers k W i hi1 hi2 _ (_, _) *
    approxDBISubchannel layers k W i hi1 hi2 _ (_, _) = _
  rw [hcur.1, hcur.2, hsucc.1, hsucc.2, hidx0, hidx1, hp.1, hp.2, dbiSwpC_apply]

/-! ### Lemma 1, Case (ii): `2 * i ∈ (layers (k + 1)).addSet` -/

private theorem halves_at_curr_of_add (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    evenHalf (u ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      u ⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩ +
      u ⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ +
      u ⟨2 * i, ((layers (k + 1)).add_mem_bounds (2 * i) hadd).2⟩ ∧
    oddHalf (u ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      u ⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ +
      u ⟨2 * i, ((layers (k + 1)).add_mem_bounds (2 * i) hadd).2⟩ := by
  have hnot_swap : 2 * i ∉ (layers (k + 1)).swapSet :=
    Finset.disjoint_right.mp (layers (k + 1)).disjoint_sets hadd
  refine ⟨?_, ?_⟩
  · rw [evenHalf_absStepMatrix_apply layers k u i hi1 hi2]
    simp only [hnot_swap, hadd, ↓reduceDIte]
  · rw [oddHalf_absStepMatrix_apply layers k u i hi1 hi2]
    simp only [hnot_swap, hadd, ↓reduceDIte]

/-- Lemma 1, case `(ii)`, phase `2 * i`:
when $2i \in \mathcal{I}_A^{(k+1)}$,
$\tilde{V}_{2i}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\dotlozenge}}$. -/
theorem approxDBISubchannel_two_mul_of_add {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiAddB (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le uPref),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le uPref),
         uPref ⟨2 * i - 2, by omega⟩) := by
  have hnot_swap : 2 * i ∉ (layers (k + 1)).swapSet :=
    Finset.disjoint_right.mp (layers (k + 1)).disjoint_sets hadd
  have hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet :=
    (prev_and_next_not_mem_allSet (layers (k + 1))
      ((layers (k + 1)).mem_allSet.mpr (Or.inr hadd))).2
  rw [approxDBISubchannel_sup_split_even_of_not_next layers hi1 hi2 hnext hW y uPref a b]
  let u0 := fun c : ZMod 2 ↦
    spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1) (by omega) (by rw [Nat.pow_succ]; omega)
      (appendBit uPref a ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) b c 0
  have hidx_fst : (⟨2 * i, ((layers (k + 1)).add_mem_bounds (2 * i) hadd).2⟩ :
      Fin (2 ^ (k + 1))) = ⟨(2 * i + 1) - 1, by omega⟩ := Fin.ext (by simp)
  have hidx_prev : (⟨(⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))).val,
      by dsimp only; omega⟩ : Fin (2 * i - 1)) = ⟨2 * i - 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hcur : ∀ c, evenHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      uPref ⟨2 * i - 2, by omega⟩ + a + b ∧
      oddHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ = a + b := fun c ↦ by
    have h := halves_at_curr_of_add layers hi1 hi2.le hadd (u0 c)
    dsimp only [u0] at h
    rw [hidx_fst, spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega),
      spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega), spliceTwo_fst] at h
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk] at h
    have hlast : (⟨2 * (i - 1) + 1, by omega⟩ : Fin ((2 * i - 1) + 1)) =
        ⟨2 * i - 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
    rw [hlast, appendBit_last, appendBit_lt _ _ _ (by simp; omega), hidx_prev] at h
    exact h
  have hsucc : ∀ c, evenHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ = b + c ∧
      oddHalf (u0 c ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ = c := fun c ↦ by
    have h := halves_at_succ_of_ori_pair layers hi2 hnot_swap hnext (u0 c)
    dsimp only [u0] at h
    have hidx' : (⟨2 * i, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨(2 * i + 1) - 1, by omega⟩ := Fin.ext (by simp)
    rw [hidx', spliceTwo_fst, spliceTwo_snd] at h
    exact h
  have hp0 := prefixOf_halves_spliceTwo_evenAppend_oddLen layers hi1 hi2 uPref a b 0
  have hp1 := prefixOf_halves_spliceTwo_evenAppend_oddLen layers hi1 hi2 uPref a b 1
  change max _ _ = _
  rw [(hcur 0).1, (hcur 1).1, (hcur 0).2, (hcur 1).2,
    (hsucc 0).1, (hsucc 1).1, (hsucc 0).2, (hsucc 1).2,
    hp0.1, hp0.2, hp1.1, hp1.2, add_zero, dbiAddB_apply]

/-- Lemma 1, case `(ii)`, phase `2 * i - 1`:
when $2i \in \mathcal{I}_A^{(k+1)}$,
$\tilde{V}_{2i-1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\dottriangledown}}$. -/
theorem approxDBISubchannel_two_mul_sub_one_of_add {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (a b : ZMod 2) :
    let uPrefCut : Fin (2 * (i - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)
    approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiAddA (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut)) := by
  have hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet :=
    (prev_and_next_not_mem_allSet (layers (k + 1))
      ((layers (k + 1)).mem_allSet.mpr (Or.inr hadd))).1
  rw [approxDBISubchannel_sup_split_odd_of_not_next layers hi1 hi2 W y uPref a b]
  dsimp only
  rw [approxDBISubchannel_two_mul_of_add layers hi1 hi2 hadd hW y _ b 0,
    approxDBISubchannel_two_mul_of_add layers hi1 hi2 hadd hW y _ b 1,
    (prefOddLen_appendBit_eq_stepPrefix layers hi1 hi2 hprev uPref a).1,
    (prefOddLen_appendBit_eq_stepPrefix layers hi1 hi2 hprev uPref a).2,
    appendBit_pred_last hi1, ← dbiAddA_eq_max_dbiAddB]

private theorem halves_at_succ_spliceTwo_oddLen
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hnot_swap : 2 * i ∉ (layers (k + 1)).swapSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1)
      (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
    evenHalf (u0 ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ = a + b ∧
    oddHalf (u0 ᵥ* absStepMatrix layers k) ⟨i, hi2⟩ = b := by
  intro u0
  have hsucc := halves_at_succ_of_ori_pair layers hi2 hnot_swap hnext u0
  dsimp only [u0] at hsucc
  have hidx_fst : (⟨2 * i, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨(2 * i + 1) - 1, by omega⟩ := Fin.ext (by simp)
  rwa [hidx_fst, spliceTwo_fst, spliceTwo_snd] at hsucc

/-- Lemma 1, case `(ii)`, phase `2 * i + 1`:
when $2i \in \mathcal{I}_A^{(k+1)}$,
$\tilde{V}_{2i+1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\vardottriangle}}$. -/
theorem approxDBISubchannel_two_mul_add_one_of_add {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i + 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiAddC (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         uPref ⟨2 * i - 2, by omega⟩, uPref ⟨2 * i - 1, by omega⟩) := by
  have hnot_swap : 2 * i ∉ (layers (k + 1)).swapSet :=
    Finset.disjoint_right.mp (layers (k + 1)).disjoint_sets hadd
  have hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet :=
    (prev_and_next_not_mem_allSet (layers (k + 1))
      ((layers (k + 1)).mem_allSet.mpr (Or.inr hadd))).2
  rw [approxDBISubchannel_sup_split layers hi1 hi2 hnext hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_add layers hi1 hi2.le hadd u0
  dsimp only [u0] at hcur
  have hidx_fst' : (⟨2 * i, ((layers (k + 1)).add_mem_bounds (2 * i) hadd).2⟩ :
      Fin (2 ^ (k + 1))) = ⟨(2 * i + 1) - 1, by omega⟩ := Fin.ext (by simp)
  rw [hidx_fst', spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega),
    spliceTwo_lt _ _ _ _ _ _ _ (by simp; omega), spliceTwo_fst] at hcur
  have hsucc := halves_at_succ_spliceTwo_oddLen layers hi1 hi2 hnot_swap hnext uPref a b
  have hp := prefixOf_halves_spliceTwo_succ_oddLen layers hi1 hi2 uPref a b
  have hidx0 : (⟨2 * (i - 1), by omega⟩ : Fin (2 * i)) = ⟨2 * i - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (i - 1) + 1, by omega⟩ : Fin (2 * i)) = ⟨2 * i - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  change approxDBISubchannel layers k W i hi1 hi2 _ (_, _) *
    approxDBISubchannel layers k W i hi1 hi2 _ (_, _) = _
  rw [hcur.1, hcur.2, hsucc.1, hsucc.2, hidx0, hidx1, hp.1, hp.2, dbiAddC_apply]

/-! ### Lemma 1, Cases (iii)--(vi): Original transforms (`2 * i ∉ (layers (k + 1)).allSet`) -/

private theorem halves_at_curr_of_not_allSet (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    evenHalf (u ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      (if h : 2 * (i - 1) ∈ (layers (k + 1)).swapSet then
        u ⟨2 * (i - 1) - 1,
          by have := ((layers (k + 1)).swap_mem_bounds _ h).2; omega⟩
      else u ⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩) +
      u ⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ ∧
    oddHalf (u ᵥ* absStepMatrix layers k) ⟨i - 1, by omega⟩ =
      u ⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ := by
  have h1 : 2 * i ∉ (layers (k + 1)).swapSet := fun h ↦
    hcurr ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  have h2 : 2 * i ∉ (layers (k + 1)).addSet := fun h ↦
    hcurr ((layers (k + 1)).mem_allSet.mpr (Or.inr h))
  refine ⟨?_, ?_⟩
  · rw [evenHalf_absStepMatrix_apply layers k u i hi1 hi2]
    simp only [h1, h2, ↓reduceDIte]
    split_ifs <;> rfl
  · rw [oddHalf_absStepMatrix_apply layers k u i hi1 hi2]
    simp only [h1, h2, ↓reduceDIte]

/-- Lemma 1, repaired cases `(v)` and `(vi)`, phase `2 * i - 1`:
when $2(i-1) \notin \mathcal{I}^{(k+1)}$ and $2i \notin \mathcal{I}^{(k+1)}$,
$\tilde{V}_{2i-1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\triangledown}}$. -/
theorem approxDBISubchannel_two_mul_sub_one_of_ori {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (a b : ZMod 2) :
    let uPrefCut : Fin (2 * (i - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)
    approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiOriA (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k) uPrefCut)) := by
  have h3 : 2 * (i - 1) ∉ (layers (k + 1)).swapSet := fun h ↦
    hprev ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  rw [approxDBISubchannel_sup_split_odd_of_not_curr layers hi1 hi2 hcurr hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i - 1)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_not_allSet layers hi1 hi2.le hcurr u0
  have hidx0 : (⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨(2 * i - 1) - 1, by omega⟩ := Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  simp only [u0, h3, ↓reduceDIte, hidx0, hidx1, spliceTwo_fst, spliceTwo_snd] at hcur
  have hp := prefixOf_halves_spliceTwo_pred_eq_stepPrefix layers hi1 hi2 hprev uPref a b
  have hnn := approxDBISubchannel_nonneg layers k hW i hi1 hi2
  change max _ _ * max _ _ = _
  rw [hcur.1, hcur.2, hp.1, hp.2,
    max_mul_max_eq_dbiOriA (hnn _ _) (hnn _ _) (hnn _ _) (hnn _ _), dbiOriA_apply]

/-- Lemma 1, cases `(v)` and `(vi)`, phase `2 * i`:
when $2(i-1) \notin \mathcal{I}_S^{(k+1)}$ and $2i \notin \mathcal{I}^{(k+1)}$,
$\tilde{V}_{2i}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\lozenge}}$ with prefix bit $u_{2i-1}$. -/
theorem approxDBISubchannel_two_mul_of_ori_not_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∉ (layers (k + 1)).swapSet)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiOriB (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le uPref),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le uPref),
         uPref ⟨2 * i - 2, by omega⟩) := by
  rw [approxDBISubchannel_sup_split_even_of_not_curr layers hi1 hi2 hcurr hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_not_allSet layers hi1 hi2.le hcurr u0
  have hidx0 : (⟨2 * (i - 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i - 2, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  simp only [u0, hprev_swap, ↓reduceDIte, hidx0, hidx1] at hcur
  rw [spliceTwo_lt _ _ _ _ _ _ _ (by dsimp only; omega), spliceTwo_fst] at hcur
  have hp := prefixOf_halves_spliceTwo_oddLen layers hi1 hi2 uPref a b
  change max (_ * _) (_ * _) = _
  rw [hcur.1, hcur.2, hp.1, hp.2, add_zero, dbiOriB_apply]

/-- Lemma 1, cases `(iii)` and `(iv)`, phase `2 * i`:
when $2(i-1) \in \mathcal{I}_S^{(k+1)}$ (so $i \ge 2$ and $2i \notin \mathcal{I}^{(k+1)}$),
$\tilde{V}_{2i}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\lozenge}}$ with swapped prefix bit
$u_{2i-2}$. -/
theorem approxDBISubchannel_two_mul_of_ori_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiOriB (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le uPref),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le uPref),
         uPref ⟨2 * i - 3, by
           have := (curr_and_prev2_not_mem_allSet (layers (k + 1)) hprev_swap).1; omega⟩) := by
  obtain ⟨hi_ge2, hcurr⟩ := curr_and_prev2_not_mem_allSet (layers (k + 1)) hprev_swap
  rw [approxDBISubchannel_sup_split_even_of_not_curr layers hi1 hi2 hcurr hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_not_allSet layers hi1 hi2.le hcurr u0
  have hidx0 : (⟨2 * (i - 1) - 1,
      by have := ((layers (k + 1)).swap_mem_bounds (2 * (i - 1)) hprev_swap).2; omega⟩ :
        Fin (2 ^ (k + 1))) =
      ⟨2 * i - 3, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  simp only [u0, hprev_swap, ↓reduceDIte, hidx0, hidx1] at hcur
  rw [spliceTwo_lt _ _ _ _ _ _ _ (by dsimp only; omega), spliceTwo_fst] at hcur
  have hp := prefixOf_halves_spliceTwo_oddLen layers hi1 hi2 uPref a b
  change max (_ * _) (_ * _) = _
  rw [hcur.1, hcur.2, hp.1, hp.2, add_zero, dbiOriB_apply]

/-- Lemma 1, case `(vi)`, phase `2 * i + 1`:
when $2(i-1) \notin \mathcal{I}_S^{(k+1)}$ and $2i, 2(i+1) \notin \mathcal{I}^{(k+1)}$,
$\tilde{V}_{2i+1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\vartriangle}}$ with
$(u_{2i-1}, u_{2i})$. -/
theorem approxDBISubchannel_two_mul_add_one_of_ori_not_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∉ (layers (k + 1)).swapSet)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i + 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiOriC (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         uPref ⟨2 * i - 2, by omega⟩, uPref ⟨2 * i - 1, by omega⟩) := by
  have h1 : 2 * i ∉ (layers (k + 1)).swapSet := fun h ↦
    hcurr ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  rw [approxDBISubchannel_sup_split layers hi1 hi2 hnext hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_not_allSet layers hi1 hi2.le hcurr u0
  simp only [u0, hprev_swap, ↓reduceDIte] at hcur
  rw [spliceTwo_lt _ _ _ _ _ _ _ (by dsimp only; omega),
    spliceTwo_lt _ _ _ _ _ _ _ (by dsimp only; omega)] at hcur
  have hsucc := halves_at_succ_spliceTwo_oddLen layers hi1 hi2 h1 hnext uPref a b
  have hp := prefixOf_halves_spliceTwo_succ_oddLen layers hi1 hi2 uPref a b
  have hidx0 : (⟨2 * (i - 1), by omega⟩ : Fin (2 * i)) = ⟨2 * i - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (i - 1) + 1, by omega⟩ : Fin (2 * i)) = ⟨2 * i - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  change approxDBISubchannel layers k W i hi1 hi2 _ (_, _) *
    approxDBISubchannel layers k W i hi1 hi2 _ (_, _) = _
  rw [hcur.1, hcur.2, hsucc.1, hsucc.2, hidx0, hidx1, hp.1, hp.2, dbiOriC_apply]

/-- Lemma 1, case `(iv)`, phase `2 * i + 1`:
when $2(i-1) \in \mathcal{I}_S^{(k+1)}$ and $2(i+1) \notin \mathcal{I}^{(k+1)}$,
$\tilde{V}_{2i+1}^{(k+1)} = (\tilde{V}_i^{(k)})^{\tilde{\vartriangle}}$ with
$(u_{2i-2}, u_{2i})$. -/
theorem approxDBISubchannel_two_mul_add_one_of_ori_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∈ (layers (k + 1)).swapSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    approxDBISubchannel layers (k + 1) W (2 * i + 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      dbiOriC (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uPref)),
         uPref ⟨2 * i - 3, by
           have := (curr_and_prev2_not_mem_allSet (layers (k + 1)) hprev_swap).1; omega⟩,
         uPref ⟨2 * i - 1, by omega⟩) := by
  obtain ⟨hi_ge2, hcurr⟩ := curr_and_prev2_not_mem_allSet (layers (k + 1)) hprev_swap
  have h1 : 2 * i ∉ (layers (k + 1)).swapSet := fun h ↦
    hcurr ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  rw [approxDBISubchannel_sup_split layers hi1 hi2 hnext hW y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * i + 1)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_not_allSet layers hi1 hi2.le hcurr u0
  have hidx0 : (⟨2 * (i - 1) - 1,
      by have := ((layers (k + 1)).swap_mem_bounds (2 * (i - 1)) hprev_swap).2; omega⟩ :
        Fin (2 ^ (k + 1))) =
      ⟨2 * i - 3, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (i - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  simp only [u0, hprev_swap, ↓reduceDIte, hidx0, hidx1] at hcur
  rw [spliceTwo_lt _ _ _ _ _ _ _ (by dsimp only; omega),
    spliceTwo_lt _ _ _ _ _ _ _ (by dsimp only; omega)] at hcur
  have hsucc := halves_at_succ_spliceTwo_oddLen layers hi1 hi2 h1 hnext uPref a b
  have hp := prefixOf_halves_spliceTwo_succ_oddLen layers hi1 hi2 uPref a b
  have hidx0' : (⟨2 * i - 3, by omega⟩ : Fin (2 * i)) =
      ⟨2 * i - 3, by
        have := (curr_and_prev2_not_mem_allSet (layers (k + 1)) hprev_swap).1; omega⟩ := rfl
  have hidx1' : (⟨2 * i - 1, by omega⟩ : Fin (2 * i)) = ⟨2 * i - 1, by omega⟩ := rfl
  change approxDBISubchannel layers k W i hi1 hi2 _ (_, _) *
    approxDBISubchannel layers k W i hi1 hi2 _ (_, _) = _
  rw [hcur.1, hcur.2, hsucc.1, hsucc.2, hidx0', hidx1', hp.1, hp.2, dbiOriC_apply]

/-! ### Rightmost-phase boundary equations at `i = 2 ^ k` -/

private theorem two_pow_succ_not_mem_allSet {k : ℕ} (L : ABSLayerSpec (k + 1)) :
    2 * 2 ^ k ∉ L.allSet := by
  intro hall; obtain ⟨_, hlt, _⟩ := L.allSet_bounds_even hall; rw [Nat.pow_succ] at hlt; omega

/-- Rightmost-phase (`i = 2 ^ k`, `1 ≤ k`) decomposition of `approxDBISubchannel` at
`2 ^ (k + 1) - 1` when `2 * (2 ^ k - 1) ∉ (layers (k + 1)).allSet`. -/
theorem approxDBISubchannel_last_eq {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k : ℕ} (hk : 1 ≤ k)
    (hprev : 2 * (2 ^ k - 1) ∉ (layers (k + 1)).allSet)
    (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * 2 ^ k - 2) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * 2 ^ k - 1 := by
      have : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by omega); omega
    let hr2 : 2 * 2 ^ k - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let uPrefCut : Fin (2 * (2 ^ k - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (2 ^ k - 1) = 2 * 2 ^ k - 2)
    approxDBISubchannel layers (k + 1) W (2 * 2 ^ k - 1) hr1 hr2 (a, b) (y, uPref) =
      approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl (a + b)
        (evenHalf y, stepEvenPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k) uPrefCut) *
      approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl b
        (oddHalf y, stepOddPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k) uPrefCut) := by
  have hpow2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hcurr : 2 * 2 ^ k ∉ (layers (k + 1)).allSet := two_pow_succ_not_mem_allSet (layers (k + 1))
  have h3 : 2 * (2 ^ k - 1) ∉ (layers (k + 1)).swapSet := fun h ↦
    hprev ((layers (k + 1)).mem_allSet.mpr (Or.inl h))
  dsimp only
  rw [approxDBISubchannel_sup_split_last layers hk W y uPref a b]
  let u0 := spliceTwo (n := 2 ^ (k + 1)) (i := 2 * 2 ^ k - 1)
    (by omega) (by rw [Nat.pow_succ]; omega) uPref a b 0
  have hcur := halves_at_curr_of_not_allSet layers Nat.one_le_two_pow le_rfl hcurr u0
  have hidx0 : (⟨2 * (2 ^ k - 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨(2 * 2 ^ k - 1) - 1, by omega⟩ := Fin.ext (by simp; omega)
  have hidx1 : (⟨2 * (2 ^ k - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * 2 ^ k - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
  simp only [u0, h3, ↓reduceDIte, hidx0, hidx1, spliceTwo_fst, spliceTwo_snd] at hcur
  have hu : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * (2 ^ k - 1) →
      u0 j = concatVec (2 * (2 ^ k - 1)) (by rw [Nat.pow_succ]; omega)
        (uPref ∘ finCongr (by omega : 2 * (2 ^ k - 1) = 2 * 2 ^ k - 2)) 0 j := by
    intro j hj
    dsimp only [u0]
    rw [spliceTwo_lt _ _ _ _ _ _ j (by omega), concatVec_lt _ _ _ _ j hj]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  have hp_even : prefixOf (2 ^ k) (by omega) (evenHalf (u0 ᵥ* absStepMatrix layers k)) =
      stepEvenPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k)
        (uPref ∘ finCongr (by omega : 2 * (2 ^ k - 1) = 2 * 2 ^ k - 2)) := by
    ext r; rw [stepEvenPrefix_def, prefixOf_apply, cutPrefix_apply]
    exact (absStepMatrix_preserves_prefix layers hprev hu).1 ⟨r.val, by omega⟩ r.isLt
  have hp_odd : prefixOf (2 ^ k) (by omega) (oddHalf (u0 ᵥ* absStepMatrix layers k)) =
      stepOddPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k)
        (uPref ∘ finCongr (by omega : 2 * (2 ^ k - 1) = 2 * 2 ^ k - 2)) := by
    ext r; rw [stepOddPrefix_def, prefixOf_apply, cutPrefix_apply]
    exact (absStepMatrix_preserves_prefix layers hprev hu).2 ⟨r.val, by omega⟩ r.isLt
  change approxBitSubchannel layers k W (2 ^ k) _ _ _ (_, _) *
    approxBitSubchannel layers k W (2 ^ k) _ _ _ (_, _) = _
  rw [hcur.1, hcur.2, hp_even, hp_odd]

private theorem approxBitSubchannel_congr_idx {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1₁ : 1 ≤ i₁) (h2₁ : i₁ ≤ 2 ^ m)
    (h1₂ : 1 ≤ i₂) (h2₂ : i₂ ≤ 2 ^ m) (a : ZMod 2)
    (y : Fin (2 ^ m) → Y) (uPref : Fin (i₁ - 1) → ZMod 2) :
    approxBitSubchannel layers m W i₁ h1₁ h2₁ a (y, uPref) =
      approxBitSubchannel layers m W i₂ h1₂ h2₂ a (y, uPref ∘ finCongr (by omega)) := by
  subst hi; rfl

/-- Rightmost-phase (`i = 2 ^ k`, `1 ≤ k`) single-bit LLR at `2 ^ (k + 1) - 1`:
$\mathbf{S}_{2^{k+1}-1}^{(k+1)} = f_-(\mathbf{S}_{2^k}^{(k)}(y_o, e_{\mathrm{pref}}),
\mathbf{S}_{2^k}^{(k)}(y_e, o_{\mathrm{pref}}))$. -/
theorem approxBitLLR_two_pow_sub_one_eq {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k : ℕ} (hk : 1 ≤ k)
    (hprev : 2 * (2 ^ k - 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin ((2 ^ (k + 1) - 1) - 1) → ZMod 2) :
    let h1 : 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by omega); omega
    let h2 : 2 ^ (k + 1) - 1 ≤ 2 ^ (k + 1) := Nat.sub_le _ _
    let uPrefCut : Fin (2 * (2 ^ k - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by rw [Nat.pow_succ]; omega : 2 * (2 ^ k - 1) = (2 ^ (k + 1) - 1) - 1)
    approxBitLLR layers (k + 1) W (2 ^ (k + 1) - 1) h1 h2 (y, uPref) =
      llrMinSum
        (approxBitLLR layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
          (evenHalf y, stepEvenPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k) uPrefCut))
        (approxBitLLR layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
          (oddHalf y, stepOddPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k) uPrefCut)) := by
  have hpow2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hr1 : 1 ≤ 2 * 2 ^ k - 1 := by omega
  have hr2 : 2 * 2 ^ k - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hpow_eq : 2 ^ (k + 1) - 1 = 2 * 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
  have hpos := approxBitSubchannel_pos layers k hW (2 ^ k) Nat.one_le_two_pow le_rfl
  dsimp only
  rw [approxBitLLR_def, approxBitLLR_def, approxBitLLR_def,
    llrMinSum_log_div (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _)]
  have hsub : ∀ a : ZMod 2,
      approxBitSubchannel layers (k + 1) W (2 ^ (k + 1) - 1)
          (by have : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by omega); omega)
          (Nat.sub_le _ _) a (y, uPref) =
        max (approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl (a + 0)
              (evenHalf y, stepEvenPrefix layers (Nat.sub_le _ 1)
                (uPref ∘ finCongr (by rw [Nat.pow_succ]; omega))) *
             approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl 0
              (oddHalf y, stepOddPrefix layers (Nat.sub_le _ 1)
                (uPref ∘ finCongr (by rw [Nat.pow_succ]; omega))))
            (approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl (a + 1)
              (evenHalf y, stepEvenPrefix layers (Nat.sub_le _ 1)
                (uPref ∘ finCongr (by rw [Nat.pow_succ]; omega))) *
             approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl 1
              (oddHalf y, stepOddPrefix layers (Nat.sub_le _ 1)
                (uPref ∘ finCongr (by rw [Nat.pow_succ]; omega)))) := by
    intro a
    rw [approxBitSubchannel_congr_idx layers (k + 1) W hpow_eq _ _ hr1 hr2.le a y uPref,
      approxBitSubchannel_eq_max_approxDBISubchannel layers (k + 1) W
        (2 * 2 ^ k - 1) hr1 hr2 a _,
      approxDBISubchannel_last_eq layers hk hprev W y _ a 0,
      approxDBISubchannel_last_eq layers hk hprev W y _ a 1]; rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [hsub 0, hsub 1]; simp only [zero_add, add_zero, h11]

/-- Rightmost-phase (`i = 2 ^ k`, `1 ≤ k`) single-bit LLR at `2 ^ (k + 1)`:
$\mathbf{S}_{2^{k+1}}^{(k+1)} = f_+(\mathbf{S}_{2^k}^{(k)}(y_o, e_{\mathrm{pref}}),
\mathbf{S}_{2^k}^{(k)}(y_e, o_{\mathrm{pref}}), u_{2^{k+1}-1})$. -/
theorem approxBitLLR_two_pow_eq {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k : ℕ} (hk : 1 ≤ k)
    (hprev : 2 * (2 ^ k - 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    let uPrefCut : Fin (2 * (2 ^ k - 1)) → ZMod 2 :=
      prefixOf (2 * 2 ^ k - 1) (by rw [Nat.pow_succ]; omega) u ∘
        finCongr (by omega : 2 * (2 ^ k - 1) = (2 * 2 ^ k - 1) - 1)
    approxBitLLR layers (k + 1) W (2 ^ (k + 1)) Nat.one_le_two_pow le_rfl
        (y, prefixOf (2 ^ (k + 1)) (by omega) u) =
      llrCheckNode
        (approxBitLLR layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
          (evenHalf y, stepEvenPrefix layers (Nat.sub_le _ 1) uPrefCut))
        (approxBitLLR layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
          (oddHalf y, stepOddPrefix layers (Nat.sub_le _ 1) uPrefCut))
        (u ⟨2 ^ (k + 1) - 2, by
          have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega⟩) := by
  have hpow2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hpow2' : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hr1 : 1 ≤ 2 * 2 ^ k - 1 := by omega
  have hr2 : 2 * 2 ^ k - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hpow_eq : 2 ^ (k + 1) = (2 * 2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
  have hpos := approxBitSubchannel_pos layers k hW (2 ^ k) Nat.one_le_two_pow le_rfl
  dsimp only
  let uPrefCut : Fin (2 * (2 ^ k - 1)) → ZMod 2 :=
    prefixOf (2 * 2 ^ k - 1) (by rw [Nat.pow_succ]; omega) u ∘
      finCongr (by omega : 2 * (2 ^ k - 1) = (2 * 2 ^ k - 1) - 1)
  rw [approxBitLLR_def, approxBitLLR_def, approxBitLLR_def,
    llrCheckNode_log_div (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) _]
  have hsucc : ∀ b : ZMod 2,
      approxBitSubchannel layers (k + 1) W (2 ^ (k + 1)) Nat.one_le_two_pow le_rfl b
          (y, prefixOf (2 ^ (k + 1)) (by omega) u) =
        approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
          (u ⟨2 ^ (k + 1) - 2, by omega⟩ + b)
          (evenHalf y, stepEvenPrefix layers (Nat.sub_le _ 1) uPrefCut) *
        approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl b
          (oddHalf y, stepOddPrefix layers (Nat.sub_le _ 1) uPrefCut) := by
    intro b
    have hcongr :
        approxBitSubchannel layers (k + 1) W (2 ^ (k + 1)) Nat.one_le_two_pow le_rfl b
          (y, prefixOf (2 ^ (k + 1)) (by omega) u) =
        approxBitSubchannel layers (k + 1) W ((2 * 2 ^ k - 1) + 1)
          (by omega) (by omega) b (y, prefixOf ((2 * 2 ^ k - 1) + 1) (by omega) u) := by
      rw [approxBitSubchannel_congr_idx layers (k + 1) W hpow_eq _ _ (by omega) (by omega) b y _]
      congr 2; ext r; simp [prefixOf_apply]
    rw [hcongr, approxBitSubchannel_succ_eq_approxDBISubchannel layers (k + 1) W
        (2 * 2 ^ k - 1) hr1 hr2 u b y,
      approxDBISubchannel_last_eq layers hk hprev W y _ _ b]
    have hidx : (⟨(2 * 2 ^ k - 1) - 1, by omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 ^ (k + 1) - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx]
  rw [hsucc 0, hsucc 1]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have huprev : u ⟨2 ^ (k + 1) - 2, by omega⟩ = 0 ∨ u ⟨2 ^ (k + 1) - 2, by omega⟩ = 1 :=
    Fin.exists_fin_two.mp ⟨_, rfl⟩
  rcases huprev with hu | hu <;> simp [uPrefCut, hu, h11]

end Papers.arxiv_2601_10808
