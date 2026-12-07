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

public import Papers.arxiv_2601_10808.DBILLRRecursion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_10808.LayerVectors

/-!
# Classical Polar Subchannel Evolution and Recursive Approximate LLR Identities

This module specializes the ABS+ machinery to empty layer transforms (`fun lam ↦
ABSLayerSpec.empty lam`) to formalize the classical Arıkan polar equations from Sections 2.1–2.2
of Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"*
(`arXiv:2601.10808v2`):

1. **Induced half-prefixes**: `classicalEvenPrefix` ($u_{1,o}^{2i-2} + u_{1,e}^{2i-2}$) and
   `classicalOddPrefix` ($u_{1,e}^{2i-2}$).
2. **Exact single-bit subchannel evolution** (Eq. (4)):
   `absSubchannelProb_empty_two_mul_sub_one` ($W_{2i-1}^{(k+1)} = (W_i^{(k)})^-$) and
   `absSubchannelProb_empty_two_mul` ($W_{2i}^{(k+1)} = (W_i^{(k)})^+$) for all $k \in \mathbb{N}$
   and $1 \le i \le 2^k$.
3. **Recursive classical approximate LLRs** (definition in Eq. (5); recursive formulas in
   Eqs. (7a)–(7b)):
   `approxBitLLR_empty_two_mul_sub_one` ($\mathbf{S}_{2i-1}^{(k+1)} = f_-(a, b)$) and
   `approxBitLLR_empty_two_mul` ($\mathbf{S}_{2i}^{(k+1)} = f_+(a, b, u_{2i-1})$) for all
   $k \in \mathbb{N}$ and $1 \le i \le 2^k$.

## Main declarations

* `Papers.arxiv_2601_10808.classicalEvenPrefix`,
  `Papers.arxiv_2601_10808.classicalOddPrefix`
* `Papers.arxiv_2601_10808.absSubchannelProb_empty_two_mul_sub_one`,
  `Papers.arxiv_2601_10808.absSubchannelProb_empty_two_mul`
* `Papers.arxiv_2601_10808.approxBitLLR_empty_two_mul_sub_one`,
  `Papers.arxiv_2601_10808.approxBitLLR_empty_two_mul`

## Source correspondence

* Section 2.1 (`G_m = F^{\otimes m}`): `ABSPolarCode.absGeneratorMatrixAt_empty`.
* Section 2.2 (Eq. (4)): `absSubchannelProb_empty_two_mul_sub_one`,
  `absSubchannelProb_empty_two_mul`.
* Section 2.2 (Eq. (5) and Eqs. (7a)–(7b)): `approxBitLLR_empty_two_mul_sub_one`,
  `approxBitLLR_empty_two_mul`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Classical half-prefixes (`u_{1,o}^{2i-2} + u_{1,e}^{2i-2}` and `u_{1,e}^{2i-2}`) -/

/-- Even-branch (1-based odd plus even entries) classical prefix
$u_{1,o}^{2i-2} + u_{1,e}^{2i-2} \in \mathbb{F}_2^{i-1}$ induced by
`uPref : Fin (2 * i - 2) → ZMod 2`. In 0-based indexing, coordinate `r` is
`uPref (2 * r) + uPref (2 * r + 1)`. -/
def classicalEvenPrefix {i : ℕ} (uPref : Fin (2 * i - 2) → ZMod 2) : Fin (i - 1) → ZMod 2 :=
  fun r ↦ uPref ⟨2 * r.val, by have := r.isLt; omega⟩ +
    uPref ⟨2 * r.val + 1, by have := r.isLt; omega⟩

/-- Odd-branch (1-based even entries) classical prefix
$u_{1,e}^{2i-2} \in \mathbb{F}_2^{i-1}$ induced by `uPref : Fin (2 * i - 2) → ZMod 2`.
In 0-based indexing, coordinate `r` is `uPref (2 * r + 1)`. -/
def classicalOddPrefix {i : ℕ} (uPref : Fin (2 * i - 2) → ZMod 2) : Fin (i - 1) → ZMod 2 :=
  fun r ↦ uPref ⟨2 * r.val + 1, by have := r.isLt; omega⟩

/-- Definitional unfolding of `classicalEvenPrefix`. -/
theorem classicalEvenPrefix_def {i : ℕ} (uPref : Fin (2 * i - 2) → ZMod 2) :
    classicalEvenPrefix uPref =
      fun r ↦ uPref ⟨2 * r.val, by have := r.isLt; omega⟩ +
        uPref ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
  rfl

/-- Definitional unfolding of `classicalOddPrefix`. -/
theorem classicalOddPrefix_def {i : ℕ} (uPref : Fin (2 * i - 2) → ZMod 2) :
    classicalOddPrefix uPref = fun r ↦ uPref ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
  rfl

@[simp]
theorem classicalEvenPrefix_apply {i : ℕ} (uPref : Fin (2 * i - 2) → ZMod 2) (r : Fin (i - 1)) :
    classicalEvenPrefix uPref r =
      uPref ⟨2 * r.val, by have := r.isLt; omega⟩ +
        uPref ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
  rfl

@[simp]
theorem classicalOddPrefix_apply {i : ℕ} (uPref : Fin (2 * i - 2) → ZMod 2) (r : Fin (i - 1)) :
    classicalOddPrefix uPref r = uPref ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
  rfl

private theorem not_mem_empty_allSet (lam x : ℕ) :
    x ∉ (ABSLayerSpec.empty lam).allSet := by
  simp [ABSLayerSpec.allSet_def]

theorem stepEvenPrefix_empty {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i - 1 ≤ 2 ^ k)
    (uPref : Fin (2 * i - 2) → ZMod 2) :
    stepEvenPrefix (fun lam ↦ ABSLayerSpec.empty lam) hi2
        (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)) =
      classicalEvenPrefix uPref := by
  ext r
  rw [stepEvenPrefix_def, cutPrefix_apply, classicalEvenPrefix_apply]
  have hr_eq : (⟨r.val, by omega⟩ : Fin (2 ^ k)) = ⟨(r.val + 1) - 1, by omega⟩ := by ext; simp
  rw [hr_eq, evenHalf_absStepMatrix_apply (fun lam ↦ ABSLayerSpec.empty lam) k _
    (r.val + 1) (by omega) (by have := r.isLt; omega)]
  have h1 : 2 * (r.val + 1) ∉ (ABSLayerSpec.empty (k + 1)).swapSet := by simp
  have h2 : 2 * (r.val + 1) ∉ (ABSLayerSpec.empty (k + 1)).addSet := by simp
  have h3 : 2 * (r.val + 1 - 1) ∉ (ABSLayerSpec.empty (k + 1)).swapSet := by simp
  simp only [h1, h2, h3, ↓reduceDIte]
  have hr_lt := r.isLt
  have h2a : 2 * (r.val + 1 - 1) < 2 * (i - 1) := by omega
  have h2b : 2 * (r.val + 1 - 1) + 1 < 2 * (i - 1) := by omega
  rw [concatVec_lt _ _ _ _ _ h2a, concatVec_lt _ _ _ _ _ h2b]
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk, Nat.add_sub_cancel]

theorem stepOddPrefix_empty {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i - 1 ≤ 2 ^ k)
    (uPref : Fin (2 * i - 2) → ZMod 2) :
    stepOddPrefix (fun lam ↦ ABSLayerSpec.empty lam) hi2
        (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)) =
      classicalOddPrefix uPref := by
  ext r
  rw [stepOddPrefix_def, cutPrefix_apply, classicalOddPrefix_apply]
  have hr_eq : (⟨r.val, by omega⟩ : Fin (2 ^ k)) = ⟨(r.val + 1) - 1, by omega⟩ := by ext; simp
  rw [hr_eq, oddHalf_absStepMatrix_apply (fun lam ↦ ABSLayerSpec.empty lam) k _
    (r.val + 1) (by omega) (by have := r.isLt; omega)]
  have h1 : 2 * (r.val + 1) ∉ (ABSLayerSpec.empty (k + 1)).swapSet := by simp
  have h2 : 2 * (r.val + 1) ∉ (ABSLayerSpec.empty (k + 1)).addSet := by simp
  simp only [h1, h2, ↓reduceDIte]
  have hr_lt := r.isLt
  have h2b : 2 * (r.val + 1 - 1) + 1 < 2 * (i - 1) := by omega
  rw [concatVec_lt _ _ _ _ _ h2b]
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk, Nat.add_sub_cancel]

private theorem stepPrefix_empty_appendBit {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (uPref : Fin (2 * i - 1) → ZMod 2) (u_2i : ZMod 2) :
    let uPrefCut : Fin (2 * i - 2) → ZMod 2 := cutPrefix (2 * i - 2) (by omega) uPref
    let u₁ : ZMod 2 := uPref ⟨2 * i - 2, by omega⟩
    let uExt : Fin (2 * i) → ZMod 2 :=
      appendBit uPref u_2i ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
    stepEvenPrefix (fun lam ↦ ABSLayerSpec.empty lam) hi2 uExt =
      appendBit (classicalEvenPrefix uPrefCut) (u₁ + u_2i) ∘
        finCongr (by omega : i = (i - 1) + 1) ∧
    stepOddPrefix (fun lam ↦ ABSLayerSpec.empty lam) hi2 uExt =
      appendBit (classicalOddPrefix uPrefCut) u_2i ∘
        finCongr (by omega : i = (i - 1) + 1) := by
  intro uPrefCut u₁ uExt
  have h1 : ∀ x, x ∉ (ABSLayerSpec.empty (k + 1)).swapSet := fun _ ↦ by simp
  have h2 : ∀ x, x ∉ (ABSLayerSpec.empty (k + 1)).addSet := fun _ ↦ by simp
  refine ⟨?_, ?_⟩
  · ext r
    rw [stepEvenPrefix_def, cutPrefix_apply]
    have hr_eq : (⟨r.val, by omega⟩ : Fin (2 ^ k)) = ⟨(r.val + 1) - 1, by omega⟩ := by ext; simp
    rw [hr_eq, evenHalf_absStepMatrix_apply (fun lam ↦ ABSLayerSpec.empty lam) k _
      (r.val + 1) (by omega) (by have := r.isLt; omega)]
    simp only [h1, h2, ↓reduceDIte]
    have hr_lt := r.isLt
    have h2a : 2 * (r.val + 1 - 1) < 2 * i := by omega
    have h2b : 2 * (r.val + 1 - 1) + 1 < 2 * i := by omega
    rw [concatVec_lt _ _ _ _ _ h2a, concatVec_lt _ _ _ _ _ h2b]
    simp only [uExt, Function.comp_apply, finCongr_apply, Fin.cast_mk]
    have hcast_eq : Fin.cast (by omega : i = (i - 1) + 1) r = ⟨r.val, by omega⟩ := rfl
    rw [hcast_eq]
    by_cases hri : r.val < i - 1
    · rw [appendBit_lt _ _ _ (by dsimp; omega), appendBit_lt _ _ _ (by dsimp; omega),
        appendBit_lt _ _ _ hri, classicalEvenPrefix_apply]
      dsimp only [uPrefCut]
      rw [cutPrefix_apply, cutPrefix_apply]
      rfl
    · have hreq : r.val = i - 1 := by omega
      have hidx : (⟨r.val, by omega⟩ : Fin ((i - 1) + 1)) = ⟨i - 1, Nat.lt_succ_self _⟩ :=
        Fin.ext hreq
      have hidx2 : (⟨2 * (r.val + 1 - 1) + 1, by omega⟩ : Fin ((2 * i - 1) + 1)) =
          ⟨2 * i - 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
      rw [hidx, appendBit_last, appendBit_lt _ _ _ (by dsimp; omega), hidx2, appendBit_last]
      congr 1
      exact congrArg uPref (Fin.ext (by simp; omega))
  · ext r
    rw [stepOddPrefix_def, cutPrefix_apply]
    have hr_eq : (⟨r.val, by omega⟩ : Fin (2 ^ k)) = ⟨(r.val + 1) - 1, by omega⟩ := by ext; simp
    rw [hr_eq, oddHalf_absStepMatrix_apply (fun lam ↦ ABSLayerSpec.empty lam) k _
      (r.val + 1) (by omega) (by have := r.isLt; omega)]
    simp only [h1, h2, ↓reduceDIte]
    have hr_lt := r.isLt
    have h2b : 2 * (r.val + 1 - 1) + 1 < 2 * i := by omega
    rw [concatVec_lt _ _ _ _ _ h2b]
    simp only [uExt, Function.comp_apply, finCongr_apply, Fin.cast_mk]
    have hcast_eq : Fin.cast (by omega : i = (i - 1) + 1) r = ⟨r.val, by omega⟩ := rfl
    rw [hcast_eq]
    by_cases hri : r.val < i - 1
    · rw [appendBit_lt _ _ _ (by dsimp; omega), appendBit_lt _ _ _ hri, classicalOddPrefix_apply]
      dsimp only [uPrefCut]
      rw [cutPrefix_apply]
      rfl
    · have hreq : r.val = i - 1 := by omega
      have hidx : (⟨r.val, by omega⟩ : Fin ((i - 1) + 1)) = ⟨i - 1, Nat.lt_succ_self _⟩ :=
        Fin.ext hreq
      have hidx2 : (⟨2 * (r.val + 1 - 1) + 1, by omega⟩ : Fin ((2 * i - 1) + 1)) =
          ⟨2 * i - 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
      rw [hidx, appendBit_last, hidx2, appendBit_last]

private theorem concatVec_appendBit_eq_spliceOne {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n)
    (uPref : Fin (i - 1) → ZMod 2) (b : ZMod 2) (uTail : Fin (n - i) → ZMod 2) :
    concatVec i hi2 (appendBit uPref b ∘ finCongr (by omega : i = (i - 1) + 1)) uTail =
      spliceOne hi1 hi2 uPref b uTail := by
  ext j
  by_cases hj1 : j.val < i - 1
  · rw [concatVec_lt i hi2 _ _ j (by omega), spliceOne_lt hi1 hi2 uPref b uTail j hj1]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
    exact appendBit_lt uPref b ⟨j.val, by omega⟩ hj1
  · by_cases hj2 : j.val = i - 1
    · have hj_eq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
      rw [hj_eq, concatVec_lt i hi2 _ _ _ (by dsimp; omega), spliceOne_eq]
      simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
      have hidx : (⟨i - 1, by omega⟩ : Fin ((i - 1) + 1)) = ⟨i - 1, Nat.lt_succ_self _⟩ := rfl
      rw [hidx, appendBit_last]
    · have hj3 : i ≤ j.val := by omega
      rw [concatVec_ge i hi2 _ _ j hj3, spliceOne_gt hi1 hi2 uPref b uTail j hj3]

private theorem spliceOne_sub_one_eq_concatVec {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (uPref : Fin (2 * i - 2) → ZMod 2) (u_2i1 : ZMod 2)
    (uTail : Fin (2 ^ (k + 1) - (2 * i - 1)) → ZMod 2) :
    let h1 : 1 ≤ 2 * i - 1 := by omega
    let h2 : 2 * i - 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let h2i1' : 2 * (i - 1) + 1 ≤ 2 ^ (k + 1) := by omega
    spliceOne h1 h2 uPref u_2i1 uTail =
      concatVec (2 * (i - 1) + 1) h2i1'
        (appendBit (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)) u_2i1)
        (uTail ∘ finCongr (by omega : 2 ^ (k + 1) - (2 * (i - 1) + 1) =
          2 ^ (k + 1) - (2 * i - 1))) := by
  ext j
  by_cases hj1 : j.val < 2 * i - 2
  · rw [spliceOne_lt _ _ _ _ _ j (by omega), concatVec_lt _ _ _ _ j (by omega),
      appendBit_lt _ _ _ (by dsimp; omega)]
    rfl
  · by_cases hj2 : j.val = 2 * i - 2
    · have hj_eq : j = ⟨(2 * i - 1) - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp; omega)
      rw [hj_eq, spliceOne_eq, concatVec_lt _ _ _ _ _ (by dsimp; omega)]
      have hidx : (⟨(2 * i - 1) - 1, by omega⟩ : Fin (2 * (i - 1) + 1)) =
          ⟨2 * (i - 1), Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
      rw [hidx, appendBit_last]
    · have hj3 : 2 * i - 1 ≤ j.val := by omega
      rw [spliceOne_gt _ _ _ _ _ j hj3, concatVec_ge _ _ _ _ j (by omega)]
      simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
      exact congrArg uTail (Fin.ext (by simp; omega))

private theorem spliceOne_two_mul_eq_concatVec {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (uPref : Fin (2 * i - 1) → ZMod 2) (u_2i : ZMod 2)
    (uTail : Fin (2 ^ (k + 1) - 2 * i) → ZMod 2) :
    let h1 : 1 ≤ 2 * i := by omega
    let h2 : 2 * i ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    spliceOne h1 h2 uPref u_2i uTail =
      concatVec (2 * i) h2
        (appendBit uPref u_2i ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1))
        uTail := by
  ext j
  by_cases hj1 : j.val < 2 * i - 1
  · rw [spliceOne_lt _ _ _ _ _ j hj1, concatVec_lt _ _ _ _ j (by omega)]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
    exact (appendBit_lt uPref u_2i ⟨j.val, by omega⟩ hj1).symm
  · by_cases hj2 : j.val = 2 * i - 1
    · have hj_eq : j = ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext hj2
      rw [hj_eq, spliceOne_eq, concatVec_lt _ _ _ _ _ (by dsimp; omega)]
      simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
      have hidx : (⟨2 * i - 1, by omega⟩ : Fin ((2 * i - 1) + 1)) =
          ⟨2 * i - 1, Nat.lt_succ_self _⟩ := rfl
      rw [hidx, appendBit_last]
    · have hj3 : 2 * i ≤ j.val := by omega
      rw [spliceOne_gt _ _ _ _ _ j hj3, concatVec_ge _ _ _ _ j hj3]

/-! ### Exact single-bit channel evolution (Eq. (4)) -/

/-- Classical polar minus-channel evolution (Eq. (4)): for empty
ABS+ layer transforms, $W_{2i-1}^{(k+1)} = (W_i^{(k)})^-$ for every $k \in \mathbb{N}$ and
$1 \le i \le 2^k$. -/
theorem absSubchannelProb_empty_two_mul_sub_one {Y : Type*} (W : ZMod 2 → Y → ℝ)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (u_2i1 : ZMod 2)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) :
    let layers := fun lam ↦ ABSLayerSpec.empty lam
    have h1 : 1 ≤ 2 * i - 1 := by omega
    have h2 : 2 * i - 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    absSubchannelProb layers (k + 1) W (2 * i - 1) h1 h2 u_2i1 (y, uPref) =
      polarMinus
        (fun b out ↦ absSubchannelProb layers k W i hi1 hi2 b out)
        u_2i1
        ((evenHalf y, classicalEvenPrefix uPref),
         (oddHalf y, classicalOddPrefix uPref)) := by
  intro layers h1 h2
  have hi_pred_lt : i - 1 < 2 ^ k := by omega
  have hnot : 2 * (i - 1) ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
  let uPrefCut : Fin (2 * (i - 1)) → ZMod 2 :=
    uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)
  let eqTailLen :
      (Fin (2 ^ (k + 1) - (2 * i - 1)) → ZMod 2) ≃
        (Fin (2 ^ (k + 1) - (2 * (i - 1) + 1)) → ZMod 2) :=
    Equiv.piCongrLeft (fun _ ↦ ZMod 2)
      (finCongr (by omega : 2 ^ (k + 1) - (2 * i - 1) = 2 ^ (k + 1) - (2 * (i - 1) + 1)))
  let eqSubLen :
      (Fin (2 ^ k - (i - 1 + 1)) → ZMod 2) ≃ (Fin (2 ^ k - i) → ZMod 2) :=
    Equiv.piCongrLeft (fun _ ↦ ZMod 2)
      (finCongr (by omega : 2 ^ k - (i - 1 + 1) = 2 ^ k - i))
  let eqProd :
      ZMod 2 × (Fin (2 ^ k - (i - 1 + 1)) → ZMod 2) ×
        (Fin (2 ^ k - (i - 1 + 1)) → ZMod 2) ≃
      ZMod 2 × (Fin (2 ^ k - i) → ZMod 2) × (Fin (2 ^ k - i) → ZMod 2) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr eqSubLen eqSubLen)
  let e := eqTailLen.trans
    ((tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1).trans eqProd)
  have hev_step : stepEvenPrefix layers hi_pred_lt.le uPrefCut = classicalEvenPrefix uPref :=
    stepEvenPrefix_empty hi1 hi_pred_lt.le uPref
  have hod_step : stepOddPrefix layers hi_pred_lt.le uPrefCut = classicalOddPrefix uPref :=
    stepOddPrefix_empty hi1 hi_pred_lt.le uPref
  have hterm : ∀ uTail : Fin (2 ^ (k + 1) - (2 * i - 1)) → ZMod 2,
      absBlockProb layers (k + 1) W y (spliceOne h1 h2 uPref u_2i1 uTail) =
        absBlockProb layers k W (evenHalf y)
          (spliceOne hi1 hi2 (classicalEvenPrefix uPref) (u_2i1 + (e uTail).1) (e uTail).2.1) *
        absBlockProb layers k W (oddHalf y)
          (spliceOne hi1 hi2 (classicalOddPrefix uPref) (e uTail).1 (e uTail).2.2) := by
    intro uTail
    rw [spliceOne_sub_one_eq_concatVec hi1 hi2 uPref u_2i1 uTail, absBlockProb_succ]
    have hfin_eq : uTail ∘ finCongr (by omega :
          2 ^ (k + 1) - (2 * (i - 1) + 1) = 2 ^ (k + 1) - (2 * i - 1)) =
        eqTailLen uTail := rfl
    rw [hfin_eq, tailStepEquivOne_evenHalf layers hi_pred_lt hnot uPrefCut u_2i1,
      tailStepEquivOne_oddHalf layers hi_pred_lt hnot uPrefCut u_2i1, hev_step, hod_step]
    have hfst : (e uTail).1 =
        (tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).1 := rfl
    have he_cong :
        concatVec ((i - 1) + 1) hi_pred_lt (appendBit (classicalEvenPrefix uPref)
          (u_2i1 + (tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).1))
          ((tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).2.1) =
        spliceOne hi1 hi2 (classicalEvenPrefix uPref) (u_2i1 + (e uTail).1) (e uTail).2.1 := by
      rw [← concatVec_appendBit_eq_spliceOne hi1 hi2]
      ext j
      by_cases hj : j.val < (i - 1) + 1
      · rw [concatVec_lt _ _ _ _ j hj, concatVec_lt _ _ _ _ j (by omega)]
        simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
        rw [← hfst]
      · rw [concatVec_ge _ _ _ _ j (by omega), concatVec_ge _ _ _ _ j (by omega)]
        change (tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).2.1 _ =
          eqSubLen ((tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1
            (eqTailLen uTail)).2.1) _
        dsimp only [eqSubLen]
        rw [Equiv.piCongrLeft_apply]
        exact congrArg _ (Fin.ext (by simp; omega))
    have ho_cong :
        concatVec ((i - 1) + 1) hi_pred_lt (appendBit (classicalOddPrefix uPref)
          (tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).1)
          ((tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).2.2) =
        spliceOne hi1 hi2 (classicalOddPrefix uPref) (e uTail).1 (e uTail).2.2 := by
      rw [← concatVec_appendBit_eq_spliceOne hi1 hi2]
      ext j
      by_cases hj : j.val < (i - 1) + 1
      · rw [concatVec_lt _ _ _ _ j hj, concatVec_lt _ _ _ _ j (by omega)]
        simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
        rw [← hfst]
      · rw [concatVec_ge _ _ _ _ j (by omega), concatVec_ge _ _ _ _ j (by omega)]
        change (tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1 (eqTailLen uTail)).2.2 _ =
          eqSubLen ((tailStepEquivOne layers hi_pred_lt hnot uPrefCut u_2i1
            (eqTailLen uTail)).2.2) _
        dsimp only [eqSubLen]
        rw [Equiv.piCongrLeft_apply]
        exact congrArg _ (Fin.ext (by simp; omega))
    rw [he_cong, ho_cong]
  rw [absSubchannelProb_def]
  rw [Fintype.sum_equiv e _ (fun p ↦
    absBlockProb layers k W (evenHalf y)
      (spliceOne hi1 hi2 (classicalEvenPrefix uPref) (u_2i1 + p.1) p.2.1) *
    absBlockProb layers k W (oddHalf y)
      (spliceOne hi1 hi2 (classicalOddPrefix uPref) p.1 p.2.2))
    (fun uTail ↦ hterm uTail)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  rw [hsum2, polarMinus_apply]
  simp_rw [absSubchannelProb_def, add_zero]
  have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hexp : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1)) := by
    rw [Nat.pow_succ]; omega
  rw [hexp, pow_add, pow_add, pow_one, mul_inv, mul_inv]
  ring

/-- Classical polar plus-channel evolution (Eq. (4)): for empty ABS+
layer transforms, $W_{2i}^{(k+1)} = (W_i^{(k)})^+$ for every $k \in \mathbb{N}$ and
$1 \le i \le 2^k$. -/
theorem absSubchannelProb_empty_two_mul {Y : Type*} (W : ZMod 2 → Y → ℝ)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (u_2i : ZMod 2)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) :
    let layers := fun lam ↦ ABSLayerSpec.empty lam
    have h1 : 1 ≤ 2 * i := by omega
    have h2 : 2 * i ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let uPrefCut : Fin (2 * i - 2) → ZMod 2 := cutPrefix (2 * i - 2) (by omega) uPref
    absSubchannelProb layers (k + 1) W (2 * i) h1 h2 u_2i (y, uPref) =
      polarPlus
        (fun b out ↦ absSubchannelProb layers k W i hi1 hi2 b out)
        u_2i
        ((evenHalf y, classicalEvenPrefix uPrefCut),
         (oddHalf y, classicalOddPrefix uPrefCut),
         uPref ⟨2 * i - 2, by omega⟩) := by
  intro layers h1 h2 uPrefCut
  have hnot : 2 * i ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
  let uExt : Fin (2 * i) → ZMod 2 :=
    appendBit uPref u_2i ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
  let e := tailStepEquiv layers hi2 hnot uExt
  have hstep := stepPrefix_empty_appendBit hi1 hi2 uPref u_2i
  have hev_step : stepEvenPrefix layers hi2 uExt =
      appendBit (classicalEvenPrefix uPrefCut) (uPref ⟨2 * i - 2, by omega⟩ + u_2i) ∘
        finCongr (by omega : i = (i - 1) + 1) := hstep.1
  have hod_step : stepOddPrefix layers hi2 uExt =
      appendBit (classicalOddPrefix uPrefCut) u_2i ∘
        finCongr (by omega : i = (i - 1) + 1) := hstep.2
  have hterm : ∀ uTail : Fin (2 ^ (k + 1) - 2 * i) → ZMod 2,
      absBlockProb layers (k + 1) W y (spliceOne h1 h2 uPref u_2i uTail) =
        absBlockProb layers k W (evenHalf y)
          (spliceOne hi1 hi2 (classicalEvenPrefix uPrefCut)
            (uPref ⟨2 * i - 2, by omega⟩ + u_2i) (e uTail).1) *
        absBlockProb layers k W (oddHalf y)
          (spliceOne hi1 hi2 (classicalOddPrefix uPrefCut) u_2i (e uTail).2) := by
    intro uTail
    rw [spliceOne_two_mul_eq_concatVec hi1 hi2 uPref u_2i uTail, absBlockProb_succ,
      tailStepEquiv_evenHalf layers hi2 hnot uExt uTail,
      tailStepEquiv_oddHalf layers hi2 hnot uExt uTail, hev_step, hod_step,
      concatVec_appendBit_eq_spliceOne hi1 hi2, concatVec_appendBit_eq_spliceOne hi1 hi2]
  rw [absSubchannelProb_def]
  rw [Fintype.sum_equiv e _ (fun p ↦
    absBlockProb layers k W (evenHalf y)
      (spliceOne hi1 hi2 (classicalEvenPrefix uPrefCut)
        (uPref ⟨2 * i - 2, by omega⟩ + u_2i) p.1) *
    absBlockProb layers k W (oddHalf y)
      (spliceOne hi1 hi2 (classicalOddPrefix uPrefCut) u_2i p.2))
    (fun uTail ↦ hterm uTail)]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, polarPlus_apply]
  rw [absSubchannelProb_def, absSubchannelProb_def]
  have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hexp : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1)) := by
    rw [Nat.pow_succ]; omega
  rw [hexp, pow_add, pow_add, pow_one, mul_inv, mul_inv]
  dsimp only
  ring

/-! ### Classical recursive approximate LLR equations (Eq. (5) and Eqs. (7a)–(7b)) -/

private theorem zmod2_cases_loc (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem approxBitLLR_congr_idx_uPref {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1₁ : 1 ≤ i₁) (h2₁ : i₁ ≤ 2 ^ m)
    (h1₂ : 1 ≤ i₂) (h2₂ : i₂ ≤ 2 ^ m) (y : Fin (2 ^ m) → Y)
    (u₁ : Fin (i₁ - 1) → ZMod 2) (u₂ : Fin (i₂ - 1) → ZMod 2)
    (hu : ∀ j : Fin (i₁ - 1), u₁ j = u₂ ⟨j.val, by omega⟩) :
    approxBitLLR layers m W i₁ h1₁ h2₁ (y, u₁) =
      approxBitLLR layers m W i₂ h1₂ h2₂ (y, u₂) := by
  subst hi
  have hu' : u₁ = u₂ := by ext j; exact hu j
  rw [hu']

/-- Classical recursive approximate LLR at odd index `2 * i - 1` (Eq. (5) and Eq. (7a)):
$\mathbf{S}_{2i-1}^{(k+1)}(y_1^n, u_1^{2i-2}) = f_-(a, b)$ for all $k \in \mathbb{N}$
and $1 \le i \le 2^k$. -/
theorem approxBitLLR_empty_two_mul_sub_one {Y : Type*} {W : ZMod 2 → Y → ℝ}
    (hW : ∀ x a, 0 < W x a) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) :
    let layers := fun lam ↦ ABSLayerSpec.empty lam
    have h1 : 1 ≤ 2 * i - 1 := by omega
    have h2 : 2 * i - 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    approxBitLLR layers (k + 1) W (2 * i - 1) h1 h2 (y, uPref) =
      llrMinSum
        (approxBitLLR layers k W i hi1 hi2 (evenHalf y, classicalEvenPrefix uPref))
        (approxBitLLR layers k W i hi1 hi2 (oddHalf y, classicalOddPrefix uPref)) := by
  intro layers h1 h2
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hi_eq : i = 1 := by simp only [pow_zero] at hi2; omega
    subst hi_eq
    have hev_congr : evenHalf y = fun _ ↦ y 0 := by
      ext j; fin_cases j; simp [evenHalf_apply]
    have hod_congr : oddHalf y = fun _ ↦ y 1 := by
      ext j; fin_cases j; simp [oddHalf_apply]
    have hpref_ev : classicalEvenPrefix uPref = fun _ ↦ 0 := by
      ext j; exfalso; have := j.isLt; simp at this
    have hpref_od : classicalOddPrefix uPref = fun _ ↦ 0 := by
      ext j; exfalso; have := j.isLt; simp at this
    rw [hev_congr, hod_congr, hpref_ev, hpref_od, approxBitLLR_zero, approxBitLLR_zero]
    have hV : ∀ a : ZMod 2,
        approxBitSubchannel layers 1 W (2 * 1 - 1) h1 h2 a (y, uPref) =
          max (W (a + 0) (y 0) * W 0 (y 1)) (W (a + 1) (y 0) * W 1 (y 1)) := by
      intro a
      rw [approxBitSubchannel_eq_max_approxDBISubchannel layers 1 W 1 le_rfl (by decide)
        a (y, uPref)]
      have huPref0 : uPref = fun _ ↦ 0 := by
        ext j; exfalso; have := j.isLt; simp at this
      rw [huPref0, approxDBISubchannel_one, approxDBISubchannel_one]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [approxBitLLR_def, hV 0, hV 1, llrMinSum_log_div (hW _ _) (hW _ _) (hW _ _) (hW _ _)]
    simp only [zero_add, add_zero, h11]
  · by_cases hi_lt : i < 2 ^ k
    · have hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
      have hcurr : 2 * i ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
      have hdbi := (dbiLLR_two_mul_sub_one_of_ori layers hi1 hi_lt hprev hcurr hW y uPref 0).1
      rw [stepObsPair_def, stepEvenPrefix_empty hi1 (by omega : i - 1 ≤ 2 ^ k) uPref,
        stepOddPrefix_empty hi1 (by omega : i - 1 ≤ 2 ^ k) uPref] at hdbi
      have hL1 := approxBitLLR_eq_dbiLeftLLR layers (k + 1) W (2 * i - 1) h1
        (by rw [Nat.pow_succ]; omega) (y, uPref)
      have hL2 := approxBitLLR_eq_dbiLeftLLR layers k W i hi1 hi_lt
        (evenHalf y, classicalEvenPrefix uPref)
      have hL3 := approxBitLLR_eq_dbiLeftLLR layers k W i hi1 hi_lt
        (oddHalf y, classicalOddPrefix uPref)
      rw [hL1, hL2, hL3]
      exact hdbi
    · have hi_eq : i = 2 ^ k := by omega
      subst hi_eq
      have hprev : 2 * (2 ^ k - 1) ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
      have hr := approxBitLLR_two_pow_sub_one_eq layers hk_pos hprev hW y
        (uPref ∘ finCongr (by rw [Nat.pow_succ]; omega :
          (2 ^ (k + 1) - 1) - 1 = 2 * 2 ^ k - 2))
      dsimp only at hr
      let uArg : Fin (2 * (2 ^ k - 1)) → ZMod 2 :=
        (uPref ∘ finCongr (by rw [Nat.pow_succ]; omega :
            (2 ^ (k + 1) - 1) - 1 = 2 * 2 ^ k - 2)) ∘
          finCongr (by rw [Nat.pow_succ]; omega :
            2 * (2 ^ k - 1) = (2 ^ (k + 1) - 1) - 1)
      have huArg : uArg =
          uPref ∘ finCongr (by omega : 2 * (2 ^ k - 1) = 2 * 2 ^ k - 2) := by
        ext j; rfl
      have hev : stepEvenPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k) uArg =
          classicalEvenPrefix uPref := by
        rw [huArg]
        exact stepEvenPrefix_empty (k := k) (i := 2 ^ k) Nat.one_le_two_pow (by omega) uPref
      have hod : stepOddPrefix layers (by omega : 2 ^ k - 1 ≤ 2 ^ k) uArg =
          classicalOddPrefix uPref := by
        rw [huArg]
        exact stepOddPrefix_empty (k := k) (i := 2 ^ k) Nat.one_le_two_pow (by omega) uPref
      rw [hev, hod] at hr
      have hcongr_lhs : approxBitLLR layers (k + 1) W (2 * 2 ^ k - 1) h1 h2 (y, uPref) =
          approxBitLLR layers (k + 1) W (2 ^ (k + 1) - 1)
            (by have : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by omega); omega)
            (Nat.sub_le _ _)
            (y, uPref ∘ finCongr (by rw [Nat.pow_succ]; omega :
              (2 ^ (k + 1) - 1) - 1 = 2 * 2 ^ k - 2)) := by
        exact approxBitLLR_congr_idx_uPref layers (k + 1) W (by rw [Nat.pow_succ]; omega)
          _ _ _ _ y _ _ fun j ↦ rfl
      rw [hcongr_lhs]
      exact hr

/-- Classical recursive approximate LLR at even index `2 * i` (Eq. (5) and Eq. (7b)):
$\mathbf{S}_{2i}^{(k+1)}(y_1^n, u_1^{2i-1}) = f_+(a, b, u_{2i-1})$ for all $k \in \mathbb{N}$ and
$1 \le i \le 2^k$. -/
theorem approxBitLLR_empty_two_mul {Y : Type*} {W : ZMod 2 → Y → ℝ}
    (hW : ∀ x a, 0 < W x a) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) :
    let layers := fun lam ↦ ABSLayerSpec.empty lam
    have h1 : 1 ≤ 2 * i := by omega
    have h2 : 2 * i ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let uPrefCut : Fin (2 * i - 2) → ZMod 2 := cutPrefix (2 * i - 2) (by omega) uPref
    approxBitLLR layers (k + 1) W (2 * i) h1 h2 (y, uPref) =
      llrCheckNode
        (approxBitLLR layers k W i hi1 hi2 (evenHalf y, classicalEvenPrefix uPrefCut))
        (approxBitLLR layers k W i hi1 hi2 (oddHalf y, classicalOddPrefix uPrefCut))
        (uPref ⟨2 * i - 2, by omega⟩) := by
  intro layers h1 h2 uPrefCut
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hi_eq : i = 1 := by simp only [pow_zero] at hi2; omega
    subst hi_eq
    have hu0_idx : (⟨2 * 1 - 2, by omega⟩ : Fin (2 * 1 - 1)) = 0 := Fin.ext rfl
    rw [hu0_idx]
    have hev_congr : evenHalf y = fun _ ↦ y 0 := by
      ext j; fin_cases j; simp [evenHalf_apply]
    have hod_congr : oddHalf y = fun _ ↦ y 1 := by
      ext j; fin_cases j; simp [oddHalf_apply]
    have hpref_ev : classicalEvenPrefix uPrefCut = fun _ ↦ 0 := by
      ext j; exfalso; have := j.isLt; simp at this
    have hpref_od : classicalOddPrefix uPrefCut = fun _ ↦ 0 := by
      ext j; exfalso; have := j.isLt; simp at this
    rw [hev_congr, hod_congr, hpref_ev, hpref_od, approxBitLLR_zero, approxBitLLR_zero]
    have hV : ∀ b : ZMod 2,
        approxBitSubchannel layers 1 W (2 * 1) h1 h2 b (y, uPref) =
          W (uPref 0 + b) (y 0) * W b (y 1) := by
      intro b
      let uFull : Fin (2 ^ 1) → ZMod 2 := fun j ↦ if j.val = 0 then uPref 0 else b
      have hsucc := approxBitSubchannel_succ_eq_approxDBISubchannel layers 1 W 1 le_rfl (by decide)
        uFull b y
      have hpref_eq : prefixOf (1 + 1) (by decide) uFull = uPref := by
        ext j
        have hj0 : j.val = 0 := by omega
        rw [prefixOf_apply]
        dsimp only [uFull]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj0)]
        exact congrArg uPref (Fin.ext hj0.symm)
      rw [hpref_eq, approxDBISubchannel_one] at hsucc
      have hsub_eq : approxBitSubchannel layers 1 W (2 * 1) h1 h2 b (y, uPref) =
          approxBitSubchannel layers 1 W (1 + 1) (by omega) (by decide) b (y, uPref) := rfl
      rw [hsub_eq, hsucc]
      simp [uFull]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [approxBitLLR_def, hV 0, hV 1, llrCheckNode_log_div (hW _ _) (hW _ _) (hW _ _) (hW _ _) _]
    rcases zmod2_cases_loc (uPref 0) with hu | hu
    · simp [hu]
    · simp [hu, h11]
  · by_cases hi_lt : i < 2 ^ k
    · have hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
      have hcurr : 2 * i ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
      let uFull : Fin (2 ^ (k + 1)) → ZMod 2 := concatVec (2 * i - 1) (by omega) uPref 0
      have hpref_cut : prefixOf (2 * i - 1) (by omega) uFull = uPrefCut := by
        ext j
        rw [prefixOf_apply]
        dsimp only [uFull, uPrefCut]
        rw [cutPrefix_apply, concatVec_lt _ _ _ _ _ (by have := j.isLt; dsimp only; omega)]
      have hu_last : uFull ⟨(2 * i - 1) - 1, by omega⟩ = uPref ⟨2 * i - 2, by omega⟩ := by
        dsimp only [uFull]
        rw [concatVec_lt _ _ _ _ _ (by dsimp only; omega)]
        exact congrArg uPref (Fin.ext (by dsimp only; omega))
      have hcongr_in : approxBitLLR layers (k + 1) W (2 * i) h1 h2 (y, uPref) =
          approxBitLLR layers (k + 1) W ((2 * i - 1) + 1) (by omega)
            (by rw [Nat.pow_succ]; omega)
            (y, prefixOf ((2 * i - 1) + 1) (by omega) uFull) := by
        refine approxBitLLR_congr_idx_uPref layers (k + 1) W (by omega) _ _ _ _ y _ _ fun j ↦ ?_
        rw [prefixOf_apply]
        dsimp only [uFull]
        rw [concatVec_lt _ _ _ _ _ (by have := j.isLt; omega)]
      rw [hcongr_in, approxBitLLR_succ_eq_dbiRightLLR layers (k + 1) W (2 * i - 1)
        (by omega) (by rw [Nat.pow_succ]; omega) y uFull, hpref_cut, hu_last]
      have hdbi := (dbiLLR_two_mul_sub_one_of_ori layers hi1 hi_lt hprev hcurr hW y uPrefCut
        (uPref ⟨2 * i - 2, by omega⟩)).2
      rw [stepObsPair_def, stepEvenPrefix_empty hi1 (by omega : i - 1 ≤ 2 ^ k) uPrefCut,
        stepOddPrefix_empty hi1 (by omega : i - 1 ≤ 2 ^ k) uPrefCut] at hdbi
      have hL2 := approxBitLLR_eq_dbiLeftLLR layers k W i hi1 hi_lt
        (evenHalf y, classicalEvenPrefix uPrefCut)
      have hL3 := approxBitLLR_eq_dbiLeftLLR layers k W i hi1 hi_lt
        (oddHalf y, classicalOddPrefix uPrefCut)
      rw [hL2, hL3]
      exact hdbi
    · have hi_eq : i = 2 ^ k := by omega
      subst hi_eq
      have hprev : 2 * (2 ^ k - 1) ∉ (layers (k + 1)).allSet := not_mem_empty_allSet (k + 1) _
      let uFull : Fin (2 ^ (k + 1)) → ZMod 2 := concatVec (2 * 2 ^ k - 1) (by omega) uPref 0
      have hr := approxBitLLR_two_pow_eq layers hk_pos hprev hW y uFull
      dsimp only at hr
      let uArg : Fin (2 * (2 ^ k - 1)) → ZMod 2 :=
        prefixOf (2 * 2 ^ k - 1) (by rw [Nat.pow_succ]; omega) uFull ∘
          finCongr (by omega : 2 * (2 ^ k - 1) = (2 * 2 ^ k - 1) - 1)
      have huArg : uArg =
          uPrefCut ∘ finCongr (by omega : 2 * (2 ^ k - 1) = 2 * 2 ^ k - 2) := by
        ext j
        simp only [uArg, uFull, Function.comp_apply, finCongr_apply, prefixOf_apply]
        dsimp only [uPrefCut]
        rw [cutPrefix_apply, concatVec_lt _ _ _ _ _ (by have := j.isLt; dsimp only; omega)]
      have hev : stepEvenPrefix layers (Nat.sub_le _ 1) uArg = classicalEvenPrefix uPrefCut := by
        rw [huArg]
        exact stepEvenPrefix_empty (k := k) (i := 2 ^ k) Nat.one_le_two_pow (by omega) uPrefCut
      have hod : stepOddPrefix layers (Nat.sub_le _ 1) uArg = classicalOddPrefix uPrefCut := by
        rw [huArg]
        exact stepOddPrefix_empty (k := k) (i := 2 ^ k) Nat.one_le_two_pow (by omega) uPrefCut
      have hu_last : uFull ⟨2 ^ (k + 1) - 2, by
          have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega⟩ =
          uPref ⟨2 * 2 ^ k - 2, by omega⟩ := by
        dsimp only [uFull]
        rw [concatVec_lt _ _ _ _ _
          (by have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; dsimp only; omega)]
        exact congrArg uPref
          (Fin.ext (by have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; dsimp only; omega))
      rw [hev, hod, hu_last] at hr
      have hcongr_in : approxBitLLR layers (k + 1) W (2 * 2 ^ k) h1 h2 (y, uPref) =
          approxBitLLR layers (k + 1) W (2 ^ (k + 1)) Nat.one_le_two_pow le_rfl
            (y, prefixOf (2 ^ (k + 1)) (by omega) uFull) := by
        refine approxBitLLR_congr_idx_uPref layers (k + 1) W
          (by rw [Nat.pow_succ]; ring) _ _ _ _ y _ _ fun j ↦ ?_
        rw [prefixOf_apply]
        dsimp only [uFull]
        rw [concatVec_lt _ _ _ _ _ (by have := j.isLt; omega)]
      rw [hcongr_in]
      exact hr

end Papers.arxiv_2601_10808
