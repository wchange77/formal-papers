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

public import Papers.arxiv_2601_10808.Lemma1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recursive DBI LLR Evolution Corollaries and Lemma 1 Counterexample

This module combines Lemma 1 (`Lemma1.lean`) with Lemma 2
(`LLRIdentities.lean`) to derive the recursive left and right
double-bit-input (DBI) LLR evolution formulas across all swap, addition, and original cases
(Section 3.1 of Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+
Polar Codes"*, `arXiv:2601.10808v2`), and proves a genuine-carrier counterexample for Lemma 1
cases `(v)`–`(vi)` (`abs-decoding.tex:L418-425`), which assume $2(i-1) \notin \mathcal{I}_S^{(m)}$
without excluding $2(i-1) \in \mathcal{I}_A^{(m)}$ (and case `(v)` omits
$2i \notin \mathcal{I}^{(m)}$): when $2(i-1) \in \mathcal{I}_A^{(m)}$, $A_n(2i-2)$ adds input bit
$u_{2i-1}$ into prefix coordinate $\tilde u_{2i-2}$, invalidating
$\tilde{V}_{2i-1}^{(m)} = (\tilde{V}_i^{(m-1)})_{-1}^{(0)}$.

## Main declarations

* `Papers.arxiv_2601_10808.dbiLLR_two_mul_sub_one_of_swap`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_of_swap`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_add_one_of_swap`
* `Papers.arxiv_2601_10808.dbiLLR_two_mul_sub_one_of_add`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_of_add`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_add_one_of_add`
* `Papers.arxiv_2601_10808.dbiLLR_two_mul_sub_one_of_ori`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_of_ori_not_prev_swap`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_of_ori_prev_swap`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_add_one_of_ori_not_prev_swap`,
  `Papers.arxiv_2601_10808.dbiLLR_two_mul_add_one_of_ori_prev_swap`
* `Papers.arxiv_2601_10808.erratumAddPrevLayers`,
  `Papers.arxiv_2601_10808.bscQuarterChannel`, `Papers.arxiv_2601_10808.erratumY1`
* `Papers.arxiv_2601_10808.lemma1_erratum_counterexample_add_prev`

## Source correspondence

* Section 3.1 (`\label{lm:approx-channels}` + `\label{lm:approx-llrs}`):
  all `dbiLLR_two_mul_*` theorems and `lemma1_erratum_counterexample_add_prev`
  (`abs-decoding.tex:L418-425`).
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Recursive DBI LLR corollaries (Lemma 1 + Lemma 2) -/

private theorem dbiLLR_two_mul_sub_one_of_transform {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    {W : ZMod 2 → Y → ℝ}
    (T : ((ZMod 2 × ZMod 2) →
      ((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2)) → ℝ) →
      (ZMod 2 × ZMod 2) →
      (((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2)) ×
       ((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2))) → ℝ)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (u₁ : ZMod 2)
    (h : ∀ a b : ZMod 2,
      approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
        (a, b) (y, uPref) =
      T (approxDBISubchannel layers k W i hi1 hi2) (a, b)
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2))),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2))))) :
    dbiLeftLLR
        (approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega))
        (y, uPref) =
      dbiLeftLLR (T (approxDBISubchannel layers k W i hi1 hi2))
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2))),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)))) ∧
    dbiRightLLR
        (approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega))
        (y, uPref) u₁ =
      dbiRightLLR (T (approxDBISubchannel layers k W i hi1 hi2))
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2))),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)))) u₁ := by
  have hL :
      dbiLeftLLR
        (approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega))
        (y, uPref) =
      dbiLeftLLR (T (approxDBISubchannel layers k W i hi1 hi2))
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2))),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)))) := by
    rw [dbiLeftLLR_def, h 0 0, h 0 1, h 1 0, h 1 1, ← dbiLeftLLR_def]
  have hR :
      dbiRightLLR
        (approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega))
        (y, uPref) u₁ =
      dbiRightLLR (T (approxDBISubchannel layers k W i hi1 hi2))
        ((evenHalf y, stepEvenPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2))),
         (oddHalf y, stepOddPrefix layers (by omega : i - 1 ≤ 2 ^ k)
          (uPref ∘ finCongr (by omega : 2 * (i - 1) = 2 * i - 2)))) u₁ := by
    rw [dbiRightLLR_def, h u₁ 0, h u₁ 1, ← dbiRightLLR_def]
  exact ⟨hL, hR⟩

/-- Pair of even- and odd-indexed observations at the recursive step. -/
def stepObsPair {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi : i - 1 ≤ 2 ^ k) (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) :
    ((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2)) ×
      ((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2)) :=
  ((evenHalf y, stepEvenPrefix layers hi (uPref ∘ finCongr (by omega))),
   (oddHalf y, stepOddPrefix layers hi (uPref ∘ finCongr (by omega))))

/-- Definitional unfolding of `stepObsPair`. -/
theorem stepObsPair_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi : i - 1 ≤ 2 ^ k) (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) :
    stepObsPair layers hi y uPref =
      ((evenHalf y, stepEvenPrefix layers hi (uPref ∘ finCongr (by omega))),
       (oddHalf y, stepOddPrefix layers hi (uPref ∘ finCongr (by omega)))) := by
  rfl

/-- Recursive left and right DBI LLRs at `2 * i - 1` in the swap case (`2 * i ∈ swapSet`). -/
theorem dbiLLR_two_mul_sub_one_of_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (u₁ : ZMod 2) :
    let p := stepObsPair layers (by omega) y uPref
    let V := approxDBISubchannel layers k W i hi1 hi2
    let V' :=
      approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V' (y, uPref) = llrMinSum (dbiLeftLLR V p.1) (dbiLeftLLR V p.2) ∧
    dbiRightLLR V' (y, uPref) u₁ =
      dbiRightLLR (dbiOriB V) (p.1, p.2, u₁) 1 +
        max 0 (dbiRightLLR (dbiSwpB V) (p.1, p.2, u₁) 0) -
        max 0 (dbiRightLLR (dbiSwpB V) (p.1, p.2, u₁) 1) := by
  dsimp only [stepObsPair]
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have htr := dbiLLR_two_mul_sub_one_of_transform layers hi1 hi2 dbiSwpA y uPref u₁
    (approxDBISubchannel_two_mul_sub_one_of_swap layers hi1 hi2 hswap
      (fun x a ↦ (hW x a).le) y uPref)
  rw [htr.1, htr.2]
  exact ⟨llr_dbiSwpA hpos _ _, rightLLR_dbiSwpA hpos _ _ u₁⟩

/-- Recursive left and right DBI LLRs at `2 * i - 1` in the addition case (`2 * i ∈ addSet`). -/
theorem dbiLLR_two_mul_sub_one_of_add {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (u₁ : ZMod 2) :
    let V := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsPair layers (by omega) y uPref
    let V' :=
      approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V' (y, uPref) = llrMinSum (dbiLeftLLR V p.1) (dbiLeftLLR V p.2) ∧
    dbiRightLLR V' (y, uPref) u₁ =
      -dbiRightLLR (dbiOriB V) (p.1, p.2, u₁) 1 +
        max 0 (dbiRightLLR (dbiAddB V) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiAddB V) (p.1, p.2, u₁) 1) := by
  dsimp only [stepObsPair]
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have htr := dbiLLR_two_mul_sub_one_of_transform layers hi1 hi2 dbiAddA y uPref u₁
    (approxDBISubchannel_two_mul_sub_one_of_add layers hi1 hi2 hadd
      (fun x a ↦ (hW x a).le) y uPref)
  rw [htr.1, htr.2]
  exact ⟨llr_dbiAddA hpos _ _, rightLLR_dbiAddA hpos _ _ u₁⟩

/-- Recursive left and right DBI LLRs at `2 * i - 1` in the original case
(`2 * (i - 1), 2 * i ∉ allSet`). -/
theorem dbiLLR_two_mul_sub_one_of_ori {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev : 2 * (i - 1) ∉ (layers (k + 1)).allSet)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (u₁ : ZMod 2) :
    let p := stepObsPair layers (by omega) y uPref
    let V := approxDBISubchannel layers k W i hi1 hi2
    let V' :=
      approxDBISubchannel layers (k + 1) W (2 * i - 1) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V' (y, uPref) = llrMinSum (dbiLeftLLR V p.1) (dbiLeftLLR V p.2) ∧
    dbiRightLLR V' (y, uPref) u₁ =
      llrCheckNode (dbiLeftLLR V p.1) (dbiLeftLLR V p.2) u₁ := by
  dsimp only [stepObsPair]
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have htr := dbiLLR_two_mul_sub_one_of_transform layers hi1 hi2 dbiOriA y uPref u₁
    (approxDBISubchannel_two_mul_sub_one_of_ori layers hi1 hi2 hprev hcurr
      (fun x a ↦ (hW x a).le) y uPref)
  rw [htr.1, htr.2]
  exact ⟨llr_dbiOriA hpos _ _, rightLLR_dbiOriA hpos _ _ u₁⟩

/-- Pair of even- and odd-indexed observations at the recursive step for odd-length prefixes. -/
def stepObsOddPair {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (y : Fin (2 ^ (k + 1)) → Y)
    (uPref : Fin (2 * i - 1) → ZMod 2) :
    ((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2)) ×
      ((Fin (2 ^ k) → Y) × (Fin (i - 1) → ZMod 2)) :=
  ((evenHalf y, evenPrefOddLen layers hi1 hi2 uPref),
   (oddHalf y, oddPrefOddLen layers hi1 hi2 uPref))

/-- Definitional unfolding of `stepObsOddPair`. -/
theorem stepObsOddPair_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k) (y : Fin (2 ^ (k + 1)) → Y)
    (uPref : Fin (2 * i - 1) → ZMod 2) :
    stepObsOddPair layers hi1 hi2 y uPref =
      ((evenHalf y, evenPrefOddLen layers hi1 hi2 uPref),
       (oddHalf y, oddPrefOddLen layers hi1 hi2 uPref)) := by
  rfl

/-- Recursive left and right DBI LLRs at `2 * i` in the swap case (`2 * i ∈ swapSet`). -/
theorem dbiLLR_two_mul_of_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y uPref
    let u₁ := uPref ⟨2 * i - 2, by omega⟩
    let V2i := approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V2i (y, uPref) =
      dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1 +
        max 0 (dbiRightLLR (dbiSwpB V_k) (p.1, p.2, u₁) 0) -
        max 0 (dbiRightLLR (dbiSwpB V_k) (p.1, p.2, u₁) 1) ∧
    dbiRightLLR V2i (y, uPref) 0 =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) -
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) ∧
    dbiRightLLR V2i (y, uPref) 1 =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) -
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
  intro V_k p u₁ V2i
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_of_swap layers hi1 hi2 hswap
    (fun x a ↦ (hW x a).le) y uPref
  have hL : dbiLeftLLR V2i (y, uPref) =
      dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1 +
        max 0 (dbiRightLLR (dbiSwpB V_k) (p.1, p.2, u₁) 0) -
        max 0 (dbiRightLLR (dbiSwpB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h 0 0, h 0 1, h 1 0, h 1 1, ← dbiLeftLLR_def]
    exact llr_dbiSwpB hpos _ _ _
  have hR0 : dbiRightLLR V2i (y, uPref) 0 =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) -
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiRightLLR_def, h 0 0, h 0 1, ← dbiRightLLR_def]
    exact rightLLR_dbiSwpB_zero hpos _ _ _
  have hR1 : dbiRightLLR V2i (y, uPref) 1 =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) -
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiRightLLR_def, h 1 0, h 1 1, ← dbiRightLLR_def]
    exact rightLLR_dbiSwpB_one hpos _ _ _
  exact ⟨hL, hR0, hR1⟩

/-- Recursive left and right DBI LLRs at `2 * i` in the addition case (`2 * i ∈ addSet`). -/
theorem dbiLLR_two_mul_of_add {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y uPref
    let u₁ := uPref ⟨2 * i - 2, by omega⟩
    let V2i := approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V2i (y, uPref) =
      -dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1 +
        max 0 (dbiRightLLR (dbiAddB V_k) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiAddB V_k) (p.1, p.2, u₁) 1) ∧
    dbiRightLLR V2i (y, uPref) 0 =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) ∧
    dbiRightLLR V2i (y, uPref) 1 =
      -dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
  intro V_k p u₁ V2i
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_of_add layers hi1 hi2 hadd
    (fun x a ↦ (hW x a).le) y uPref
  have hL : dbiLeftLLR V2i (y, uPref) =
      -dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1 +
        max 0 (dbiRightLLR (dbiAddB V_k) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiAddB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h 0 0, h 0 1, h 1 0, h 1 1, ← dbiLeftLLR_def]
    exact llr_dbiAddB hpos _ _ _
  have hR0 : dbiRightLLR V2i (y, uPref) 0 =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiRightLLR_def, h 0 0, h 0 1, ← dbiRightLLR_def]
    exact rightLLR_dbiAddB_zero hpos _ _ _
  have hR1 : dbiRightLLR V2i (y, uPref) 1 =
      -dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiRightLLR_def, h 1 0, h 1 1, ← dbiRightLLR_def]
    exact rightLLR_dbiAddB_one hpos _ _ _
  exact ⟨hL, hR0, hR1⟩

/-- Recursive left and right DBI LLRs at `2 * i` in the original case (`2 * (i - 1) ∉ swapSet`,
`2 * i ∉ allSet`). -/
theorem dbiLLR_two_mul_of_ori_not_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∉ (layers (k + 1)).swapSet)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (u₂ : ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y uPref
    let u₁ := uPref ⟨2 * i - 2, by omega⟩
    let V2i := approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V2i (y, uPref) = llrCheckNode (dbiLeftLLR V_k p.1) (dbiLeftLLR V_k p.2) u₁ ∧
    dbiRightLLR V2i (y, uPref) u₂ =
      llrMinSum (dbiRightLLR V_k p.1 (u₁ + u₂)) (dbiRightLLR V_k p.2 u₂) := by
  intro V_k p u₁ V2i
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_of_ori_not_prev_swap layers hi1 hi2 hprev_swap hcurr
    (fun x a ↦ (hW x a).le) y uPref
  have hL :
      dbiLeftLLR V2i (y, uPref) = llrCheckNode (dbiLeftLLR V_k p.1) (dbiLeftLLR V_k p.2) u₁ := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h 0 0, h 0 1, h 1 0, h 1 1, ← dbiLeftLLR_def]
    exact llr_dbiOriB hpos _ _ _
  have hR : dbiRightLLR V2i (y, uPref) u₂ =
      llrMinSum (dbiRightLLR V_k p.1 (u₁ + u₂)) (dbiRightLLR V_k p.2 u₂) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiRightLLR_def, h u₂ 0, h u₂ 1, ← dbiRightLLR_def]
    exact rightLLR_dbiOriB hpos _ _ _ u₂
  exact ⟨hL, hR⟩

/-- Recursive left and right DBI LLRs at `2 * i` when `2 * (i - 1) ∈ swapSet`. -/
theorem dbiLLR_two_mul_of_ori_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (u₂ : ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y uPref
    let u₁ := uPref ⟨2 * i - 3, by
      have := ((layers (k + 1)).swap_mem_bounds _ hprev_swap).1; omega⟩
    let V2i := approxDBISubchannel layers (k + 1) W (2 * i) (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V2i (y, uPref) = llrCheckNode (dbiLeftLLR V_k p.1) (dbiLeftLLR V_k p.2) u₁ ∧
    dbiRightLLR V2i (y, uPref) u₂ =
      llrMinSum (dbiRightLLR V_k p.1 (u₁ + u₂)) (dbiRightLLR V_k p.2 u₂) := by
  intro V_k p u₁ V2i
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_of_ori_prev_swap layers hi1 hi2 hprev_swap
    (fun x a ↦ (hW x a).le) y uPref
  have hL :
      dbiLeftLLR V2i (y, uPref) = llrCheckNode (dbiLeftLLR V_k p.1) (dbiLeftLLR V_k p.2) u₁ := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h 0 0, h 0 1, h 1 0, h 1 1, ← dbiLeftLLR_def]
    exact llr_dbiOriB hpos _ _ _
  have hR : dbiRightLLR V2i (y, uPref) u₂ =
      llrMinSum (dbiRightLLR V_k p.1 (u₁ + u₂)) (dbiRightLLR V_k p.2 u₂) := by
    dsimp only [V2i, V_k, p, stepObsOddPair, u₁]
    rw [dbiRightLLR_def, h u₂ 0, h u₂ 1, ← dbiRightLLR_def]
    exact rightLLR_dbiOriB hpos _ _ _ u₂
  exact ⟨hL, hR⟩

private theorem cutPrefix_appendBit_oddLen {i : ℕ} (hi1 : 1 ≤ i)
    (uPref : Fin (2 * i - 1) → ZMod 2) (b : ZMod 2) :
    cutPrefix (2 * i - 1) (by omega)
      (appendBit uPref b ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) = uPref := by
  ext j; rw [cutPrefix_apply]; simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  exact appendBit_lt uPref b ⟨j.val, by omega⟩ j.isLt

private theorem appendBit_oddLen_last {i : ℕ} (hi1 : 1 ≤ i)
    (uPref : Fin (2 * i - 1) → ZMod 2) (b : ZMod 2) :
    (appendBit uPref b ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1))
      ⟨2 * i - 1, by omega⟩ = b := by
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  have hidx : (⟨2 * i - 1, by omega⟩ : Fin ((2 * i - 1) + 1)) =
      ⟨2 * i - 1, Nat.lt_succ_self _⟩ := rfl
  rw [hidx, appendBit_last]

private theorem appendBit_oddLen_prev {i : ℕ} (hi1 : 1 ≤ i)
    (uPref : Fin (2 * i - 1) → ZMod 2) (b : ZMod 2) :
    (appendBit uPref b ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1))
      ⟨2 * i - 2, by omega⟩ = uPref ⟨2 * i - 2, by omega⟩ := by
  have hlt : 2 * i - 2 < 2 * i - 1 := by omega
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  exact appendBit_lt uPref b ⟨2 * i - 2, by omega⟩ hlt

/-- Recursive left (for `u₂ ∈ {0, 1}`) and right DBI LLRs at `2 * i + 1` in the swap case
(`2 * i ∈ swapSet`). -/
theorem dbiLLR_two_mul_add_one_of_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hswap : 2 * i ∈ (layers (k + 1)).swapSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2)
    (uFull : Fin (2 * i) → ZMod 2) (b : ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y uPref
    let u₁ := uPref ⟨2 * i - 2, by omega⟩
    let V2i1 := approxDBISubchannel layers (k + 1) W (2 * i + 1)
      (by omega) (by rw [Nat.pow_succ]; omega)
    let ext0 : Fin (2 * i) → ZMod 2 :=
      appendBit uPref 0 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
    let ext1 : Fin (2 * i) → ZMod 2 :=
      appendBit uPref 1 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
    dbiLeftLLR V2i1 (y, ext0) =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) -
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) ∧
    dbiLeftLLR V2i1 (y, ext1) =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) -
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) ∧
    dbiRightLLR V2i1 (y, uFull) b =
      llrCheckNode
        (dbiRightLLR V_k
          (evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull))
          (uFull ⟨2 * i - 2, by omega⟩ + b))
        (dbiRightLLR V_k
          (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull)) b)
        (uFull ⟨2 * i - 1, by omega⟩) := by
  intro V_k p u₁ V2i1
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_add_one_of_swap layers hi1 hi2 hswap
    (fun x a ↦ (hW x a).le) y
  have hL1 :
      dbiLeftLLR (approxDBISubchannel layers (k + 1) W (2 * i + 1)
          (by omega) (by rw [Nat.pow_succ]; omega))
        (y, appendBit uPref 0 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) -
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h _ 0 0, h _ 1 0, h _ 0 1, h _ 1 1, ← dbiLeftLLR_def]
    simp only [cutPrefix_appendBit_oddLen hi1, appendBit_oddLen_last hi1, appendBit_oddLen_prev hi1]
    exact llr_dbiSwpC_zero hpos _ _ _
  have hL2 :
      dbiLeftLLR (approxDBISubchannel layers (k + 1) W (2 * i + 1)
          (by omega) (by rw [Nat.pow_succ]; omega))
        (y, appendBit uPref 1 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) -
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h _ 0 0, h _ 1 0, h _ 0 1, h _ 1 1, ← dbiLeftLLR_def]
    simp only [cutPrefix_appendBit_oddLen hi1, appendBit_oddLen_last hi1, appendBit_oddLen_prev hi1]
    exact llr_dbiSwpC_one hpos _ _ _
  have hR :
      dbiRightLLR (approxDBISubchannel layers (k + 1) W (2 * i + 1)
          (by omega) (by rw [Nat.pow_succ]; omega)) (y, uFull) b =
      llrCheckNode
        (dbiRightLLR V_k
          (evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull))
          (uFull ⟨2 * i - 2, by omega⟩ + b))
        (dbiRightLLR V_k
          (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull)) b)
        (uFull ⟨2 * i - 1, by omega⟩) := by
    dsimp only [V_k]
    rw [dbiRightLLR_def, h uFull b 0, h uFull b 1, ← dbiRightLLR_def]
    exact rightLLR_dbiSwpC hpos _ _ _ _ b
  exact ⟨hL1, hL2, hR⟩

/-- Recursive left (for `u₂ ∈ {0, 1}`) and right DBI LLRs at `2 * i + 1` in the addition case
(`2 * i ∈ addSet`). -/
theorem dbiLLR_two_mul_add_one_of_add {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hadd : 2 * i ∈ (layers (k + 1)).addSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2)
    (uFull : Fin (2 * i) → ZMod 2) (b : ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y uPref
    let u₁ := uPref ⟨2 * i - 2, by omega⟩
    let V2i1 := approxDBISubchannel layers (k + 1) W (2 * i + 1)
      (by omega) (by rw [Nat.pow_succ]; omega)
    let ext0 : Fin (2 * i) → ZMod 2 :=
      appendBit uPref 0 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
    let ext1 : Fin (2 * i) → ZMod 2 :=
      appendBit uPref 1 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
    dbiLeftLLR V2i1 (y, ext0) =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) ∧
    dbiLeftLLR V2i1 (y, ext1) =
      -dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) ∧
    dbiRightLLR V2i1 (y, uFull) b =
      llrCheckNode
        (dbiRightLLR V_k
          (evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull))
          (uFull ⟨2 * i - 2, by omega⟩ + uFull ⟨2 * i - 1, by omega⟩ + b))
        (dbiRightLLR V_k
          (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull))
          (uFull ⟨2 * i - 1, by omega⟩ + b))
        b := by
  intro V_k p u₁ V2i1
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_add_one_of_add layers hi1 hi2 hadd
    (fun x a ↦ (hW x a).le) y
  have hL1 :
      dbiLeftLLR (approxDBISubchannel layers (k + 1) W (2 * i + 1)
          (by omega) (by rw [Nat.pow_succ]; omega))
        (y, appendBit uPref 0 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) =
      dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h _ 0 0, h _ 1 0, h _ 0 1, h _ 1 1, ← dbiLeftLLR_def]
    simp only [cutPrefix_appendBit_oddLen hi1, appendBit_oddLen_last hi1, appendBit_oddLen_prev hi1]
    exact llr_dbiAddC_zero hpos _ _ _
  have hL2 :
      dbiLeftLLR (approxDBISubchannel layers (k + 1) W (2 * i + 1)
          (by omega) (by rw [Nat.pow_succ]; omega))
        (y, appendBit uPref 1 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) =
      -dbiLeftLLR (dbiOriB V_k) (p.1, p.2, u₁) +
        max 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 0) +
        min 0 (dbiRightLLR (dbiOriB V_k) (p.1, p.2, u₁) 1) := by
    dsimp only [V_k, p, stepObsOddPair, u₁]
    rw [dbiLeftLLR_def, h _ 0 0, h _ 1 0, h _ 0 1, h _ 1 1, ← dbiLeftLLR_def]
    simp only [cutPrefix_appendBit_oddLen hi1, appendBit_oddLen_last hi1, appendBit_oddLen_prev hi1]
    exact llr_dbiAddC_one hpos _ _ _
  have hR :
      dbiRightLLR (approxDBISubchannel layers (k + 1) W (2 * i + 1)
          (by omega) (by rw [Nat.pow_succ]; omega)) (y, uFull) b =
      llrCheckNode
        (dbiRightLLR V_k
          (evenHalf y, evenPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull))
          (uFull ⟨2 * i - 2, by omega⟩ + uFull ⟨2 * i - 1, by omega⟩ + b))
        (dbiRightLLR V_k
          (oddHalf y, oddPrefOddLen layers hi1 hi2.le (cutPrefix (2 * i - 1) (by omega) uFull))
          (uFull ⟨2 * i - 1, by omega⟩ + b))
        b := by
    dsimp only [V_k]
    rw [dbiRightLLR_def, h uFull b 0, h uFull b 1, ← dbiRightLLR_def]
    exact rightLLR_dbiAddC hpos _ _ _ _ b
  exact ⟨hL1, hL2, hR⟩

/-- Recursive left and right DBI LLRs at `2 * i + 1` in the original case
(`2 * (i - 1) ∉ swapSet`, `2 * i, 2 * (i + 1) ∉ allSet`). -/
theorem dbiLLR_two_mul_add_one_of_ori_not_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∉ (layers (k + 1)).swapSet)
    (hcurr : 2 * i ∉ (layers (k + 1)).allSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (b : ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y (cutPrefix (2 * i - 1) (by omega) uPref)
    let u₁ := uPref ⟨2 * i - 2, by omega⟩
    let u₂ := uPref ⟨2 * i - 1, by omega⟩
    let r₁ := dbiRightLLR V_k p.1 (u₁ + u₂)
    let r₂ := dbiRightLLR V_k p.2 u₂
    let V2i1 := approxDBISubchannel layers (k + 1) W (2 * i + 1)
      (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V2i1 (y, uPref) = llrMinSum r₁ r₂ ∧
    dbiRightLLR V2i1 (y, uPref) b = llrCheckNode r₁ r₂ b := by
  intro V_k p u₁ u₂ r₁ r₂ V2i1
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_add_one_of_ori_not_prev_swap layers hi1 hi2 hprev_swap
    hcurr hnext (fun x a ↦ (hW x a).le) y uPref
  have hL : dbiLeftLLR V2i1 (y, uPref) = llrMinSum r₁ r₂ := by
    dsimp only [V2i1, p, stepObsOddPair, u₁, u₂, r₁, r₂]
    rw [dbiLeftLLR_def, h 0 0, h 1 0, h 0 1, h 1 1, ← dbiLeftLLR_def]
    exact llr_dbiOriC hpos _ _ _ _
  have hR : dbiRightLLR V2i1 (y, uPref) b = llrCheckNode r₁ r₂ b := by
    dsimp only [V2i1, p, stepObsOddPair, u₁, u₂, r₁, r₂]
    rw [dbiRightLLR_def, h b 0, h b 1, ← dbiRightLLR_def]
    exact rightLLR_dbiOriC hpos _ _ _ _ b
  exact ⟨hL, hR⟩

/-- Recursive left and right DBI LLRs at `2 * i + 1` when `2 * (i - 1) ∈ swapSet` and
`2 * (i + 1) ∉ allSet`. -/
theorem dbiLLR_two_mul_add_one_of_ori_prev_swap {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hprev_swap : 2 * (i - 1) ∈ (layers (k + 1)).swapSet)
    (hnext : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (b : ZMod 2) :
    let V_k := approxDBISubchannel layers k W i hi1 hi2
    let p := stepObsOddPair layers hi1 hi2.le y (cutPrefix (2 * i - 1) (by omega) uPref)
    let u₁ := uPref ⟨2 * i - 3, by
      have := ((layers (k + 1)).swap_mem_bounds _ hprev_swap).1; omega⟩
    let u₂ := uPref ⟨2 * i - 1, by omega⟩
    let r₁ := dbiRightLLR V_k p.1 (u₁ + u₂)
    let r₂ := dbiRightLLR V_k p.2 u₂
    let V2i1 := approxDBISubchannel layers (k + 1) W (2 * i + 1)
      (by omega) (by rw [Nat.pow_succ]; omega)
    dbiLeftLLR V2i1 (y, uPref) = llrMinSum r₁ r₂ ∧
    dbiRightLLR V2i1 (y, uPref) b = llrCheckNode r₁ r₂ b := by
  intro V_k p u₁ u₂ r₁ r₂ V2i1
  have hpos := approxDBISubchannel_pos layers k hW i hi1 hi2
  have h := approxDBISubchannel_two_mul_add_one_of_ori_prev_swap layers hi1 hi2 hprev_swap
    hnext (fun x a ↦ (hW x a).le) y uPref
  have hL : dbiLeftLLR V2i1 (y, uPref) = llrMinSum r₁ r₂ := by
    dsimp only [V2i1, p, stepObsOddPair, u₁, u₂, r₁, r₂]
    rw [dbiLeftLLR_def, h 0 0, h 1 0, h 0 1, h 1 1, ← dbiLeftLLR_def]
    exact llr_dbiOriC hpos _ _ _ _
  have hR : dbiRightLLR V2i1 (y, uPref) b = llrCheckNode r₁ r₂ b := by
    dsimp only [V2i1, p, stepObsOddPair, u₁, u₂, r₁, r₂]
    rw [dbiRightLLR_def, h b 0, h b 1, ← dbiRightLLR_def]
    exact rightLLR_dbiOriC hpos _ _ _ _ b
  exact ⟨hL, hR⟩

/-! ### Genuine-carrier counterexample for Lemma 1 cases (v)–(vi) -/

/-- Layer specification for the $m = 3$ counterexample with $\mathcal{I}_S^{(3)} = \emptyset$
and $\mathcal{I}_A^{(3)} = \{2\}$. -/
def erratumAddPrevLayers : (lam : ℕ) → ABSLayerSpec lam
  | 3 =>
    { swapSet := ∅
      addSet := {2}
      swap_mem_bounds := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      add_mem_bounds := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; decide
      swap_even := fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)
      add_even := fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact ⟨1, rfl⟩
      disjoint_sets := Finset.disjoint_empty_left _
      spacing := fun a ha b hb hab ↦ by
        rw [Finset.empty_union, Finset.mem_singleton] at ha hb
        exact False.elim (hab (ha.trans hb.symm)) }
  | m => ABSLayerSpec.empty m

/-- Binary symmetric channel with crossover probability $1/4$ (`W x y = 3/4` if `x = y` else
`1/4`). -/
noncomputable def bscQuarterChannel : ZMod 2 → ZMod 2 → ℝ :=
  fun x y ↦ if x = y then 3 / 4 else 1 / 4

/-- Indicator output vector $y \in \mathbb{F}_2^8$ supported at coordinate $1$. -/
def erratumY1 : Fin (2 ^ 3) → ZMod 2 :=
  fun j ↦ if j = ⟨1, by decide⟩ then 1 else 0

private theorem prod_bscQuarter_le {n : ℕ} (s : Finset (Fin n)) (x y : Fin n → ZMod 2) :
    ∏ j ∈ s, bscQuarterChannel (x j) (y j) ≤ (3 / 4 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha_le : bscQuarterChannel (x a) (y a) ≤ 3 / 4 := by
      dsimp only [bscQuarterChannel]; split_ifs <;> norm_num
    have hprod_nn : 0 ≤ ∏ j ∈ s, bscQuarterChannel (x j) (y j) :=
      Finset.prod_nonneg fun j _ ↦ by dsimp only [bscQuarterChannel]; split_ifs <;> norm_num
    exact mul_le_mul ha_le ih hprod_nn (by norm_num)

private theorem erratum_blockProb_two (y : Fin (2 ^ 2) → ZMod 2) (u : Fin (2 ^ 2) → ZMod 2) :
    absBlockProb erratumAddPrevLayers 2 bscQuarterChannel y u =
      bscQuarterChannel (u 0 + u 1 + u 2 + u 3) (y 0) *
      bscQuarterChannel (u 2 + u 3) (y 2) *
      bscQuarterChannel (u 1 + u 3) (y 1) *
      bscQuarterChannel (u 3) (y 3) := by
  rw [absBlockProb_succ, absBlockProb_one, absBlockProb_one]
  set w := u ᵥ* absStepMatrix erratumAddPrevLayers 1
  have he0 : evenHalf w 0 = u 0 + u 1 := by
    change evenHalf w ⟨1 - 1, by decide⟩ = _
    rw [evenHalf_absStepMatrix_apply erratumAddPrevLayers 1 u 1 le_rfl (by decide)]
    simp [erratumAddPrevLayers]
  have he1 : evenHalf w 1 = u 2 + u 3 := by
    change evenHalf w ⟨2 - 1, by decide⟩ = _
    rw [evenHalf_absStepMatrix_apply erratumAddPrevLayers 1 u 2 (by decide) le_rfl]
    simp [erratumAddPrevLayers]
  have ho0 : oddHalf w 0 = u 1 := by
    change oddHalf w ⟨1 - 1, by decide⟩ = _
    rw [oddHalf_absStepMatrix_apply erratumAddPrevLayers 1 u 1 le_rfl (by decide)]
    simp [erratumAddPrevLayers]
  have ho1 : oddHalf w 1 = u 3 := by
    change oddHalf w ⟨2 - 1, by decide⟩ = _
    rw [oddHalf_absStepMatrix_apply erratumAddPrevLayers 1 u 2 (by decide) le_rfl]
    simp [erratumAddPrevLayers]
  rw [he0, he1, ho0, ho1]
  simp only [evenHalf_apply, oddHalf_apply, Fin.val_zero, Fin.val_one]
  have hy0 : (⟨2 * 0, by decide⟩ : Fin 4) = 0 := rfl
  have hy2 : (⟨2 * 1, by decide⟩ : Fin 4) = 2 := rfl
  have hy1 : (⟨2 * 0 + 1, by decide⟩ : Fin 4) = 1 := rfl
  have hy3 : (⟨2 * 1 + 1, by decide⟩ : Fin 4) = 3 := rfl
  rw [hy0, hy2, hy1, hy3]; ring_nf

private theorem erratum_u0_eval (a b : ZMod 2) :
    let u0 := spliceTwo (by decide : 1 ≤ 3) (by decide : 3 < 2 ^ 3) 0 a b 0
    ∀ j : Fin (2 ^ 3), u0 j = if j = 2 then a else if j = 3 then b else 0 := by
  intro u0 j; fin_cases j
  · exact spliceTwo_lt _ _ _ _ _ _ ⟨0, by decide⟩ (by decide)
  · exact spliceTwo_lt _ _ _ _ _ _ ⟨1, by decide⟩ (by decide)
  · exact spliceTwo_fst _ _ _ _ _ _
  · exact spliceTwo_snd _ _ _ _ _ _
  all_goals exact spliceTwo_gt _ _ _ _ _ _ _ (by decide)

private theorem erratum_lhs_at_zero_zero :
    approxDBISubchannel erratumAddPrevLayers 3 bscQuarterChannel 3
      (by decide) (by decide) (0, 0) (0, 0) = (3 / 4 : ℝ) ^ 8 := by
  rw [approxDBISubchannel_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
    rw [absBlockProb_def]; simpa using prod_bscQuarter_le Finset.univ _ _
  · refine le_trans ?_
      (Finset.le_sup'
        (fun uTail ↦ absBlockProb erratumAddPrevLayers 3 bscQuarterChannel 0
          (spliceTwo (by decide : 1 ≤ 3) (by decide : 3 < 2 ^ 3) 0 0 0 uTail))
        (Finset.mem_univ 0))
    have hzero : spliceTwo (by decide : 1 ≤ 3) (by decide : 3 < 2 ^ 3) 0 0 0 0 = 0 := by
      ext j; simp [erratum_u0_eval]
    rw [absBlockProb_def, hzero, Matrix.zero_vecMul]
    simp only [Pi.zero_apply, bscQuarterChannel, ↓reduceIte]; norm_num

private theorem evenHalf_erratumY1 : evenHalf erratumY1 = 0 := by
  ext j; fin_cases j <;> simp [evenHalf_apply, erratumY1]

private theorem oddHalf_erratumY1 :
    oddHalf erratumY1 = fun j : Fin (2 ^ 2) ↦ if j = 0 then 1 else 0 := by
  ext j; fin_cases j <;> simp [oddHalf_apply, erratumY1]

private theorem bscQuarterChannel_of_eq {a b : ZMod 2} (h : a = b) :
    bscQuarterChannel a b = 3 / 4 := by
  dsimp [bscQuarterChannel]; exact ite_eq_left h

private theorem bscQuarterChannel_of_ne {a b : ZMod 2} (h : a ≠ b) :
    bscQuarterChannel a b = 1 / 4 := by
  dsimp [bscQuarterChannel]; exact ite_eq_right h

private theorem erratum_lhs_at_one_zero_y1_ge :
    (3 / 4 : ℝ) ^ 7 * (1 / 4) ≤
      approxDBISubchannel erratumAddPrevLayers 3 bscQuarterChannel 3
        (by decide) (by decide) (1, 0) (erratumY1, 0) := by
  rw [approxDBISubchannel_def]
  refine le_trans ?_
    (Finset.le_sup'
      (fun uTail ↦ absBlockProb erratumAddPrevLayers 3 bscQuarterChannel erratumY1
        (spliceTwo (by decide : 1 ≤ 3) (by decide : 3 < 2 ^ 3) 0 1 0 uTail))
      (Finset.mem_univ 0))
  rw [absBlockProb_succ, evenHalf_erratumY1, oddHalf_erratumY1,
    erratum_blockProb_two, erratum_blockProb_two]
  set u0 := spliceTwo (by decide : 1 ≤ 3) (by decide : 3 < 2 ^ 3) 0 1 0 0
  set w := u0 ᵥ* absStepMatrix erratumAddPrevLayers 2
  have hu := erratum_u0_eval 1 0
  have he : ∀ r : Fin 4, evenHalf w r = if r = 0 ∨ r = 1 then 1 else 0 := by
    intro r; change evenHalf w ⟨(r.val + 1) - 1, by omega⟩ = _
    rw [evenHalf_absStepMatrix_apply erratumAddPrevLayers 2 u0 (r.val + 1) (by omega) (by omega)]
    fin_cases r <;> simp [erratumAddPrevLayers, u0, hu]
  have ho : ∀ r : Fin 4, oddHalf w r = if r = 0 then 1 else 0 := by
    intro r; change oddHalf w ⟨(r.val + 1) - 1, by omega⟩ = _
    rw [oddHalf_absStepMatrix_apply erratumAddPrevLayers 2 u0 (r.val + 1) (by omega) (by omega)]
    fin_cases r <;> simp [erratumAddPrevLayers, u0, hu]
  simp only [he, ho, Pi.zero_apply]
  repeat first
    | rw [bscQuarterChannel_of_eq (by decide)]
    | rw [bscQuarterChannel_of_ne (by decide)]
  norm_num

private theorem spliceTwo_four_eval (p c d t : ZMod 2) :
    let u := spliceTwo (by decide : 1 ≤ 2) (by decide : 2 < 2 ^ 2)
      (fun _ : Fin (2 - 1) ↦ p) c d (fun _ : Fin (2 ^ 2 - (2 + 1)) ↦ t)
    u 0 = p ∧ u 1 = c ∧ u 2 = d ∧ u 3 = t :=
  ⟨spliceTwo_lt _ _ _ c d _ ⟨0, by decide⟩ (by decide), spliceTwo_fst _ _ _ c d _,
   spliceTwo_snd _ _ _ c d _, spliceTwo_gt _ _ _ c d _ ⟨3, by decide⟩ (by decide)⟩

private theorem erratum_v2_eval (y : Fin (2 ^ 2) → ZMod 2) (p c d : ZMod 2) :
    approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
      (by decide) (by decide) (c, d) (y, fun _ ↦ p) =
    max (absBlockProb erratumAddPrevLayers 2 bscQuarterChannel y
          (spliceTwo (by decide : 1 ≤ 2) (by decide : 2 < 2 ^ 2) (fun _ ↦ p) c d
            (fun _ : Fin (2 ^ 2 - (2 + 1)) ↦ (0 : ZMod 2))))
        (absBlockProb erratumAddPrevLayers 2 bscQuarterChannel y
          (spliceTwo (by decide : 1 ≤ 2) (by decide : 2 < 2 ^ 2) (fun _ ↦ p) c d
            (fun _ : Fin (2 ^ 2 - (2 + 1)) ↦ (1 : ZMod 2)))) := by
  rw [approxDBISubchannel_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨uTail ⟨0, by decide⟩, rfl⟩ with h0 | h1
    · have ht : uTail = fun _ ↦ 0 := by ext j; fin_cases j; exact h0
      rw [ht]; exact le_max_left _ _
    · have ht : uTail = fun _ ↦ 1 := by ext j; fin_cases j; exact h1
      rw [ht]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact Finset.le_sup' (fun uTail ↦ absBlockProb erratumAddPrevLayers 2 bscQuarterChannel y
        (spliceTwo (by decide : 1 ≤ 2) (by decide : 2 < 2 ^ 2) (fun _ ↦ p) c d uTail))
        (Finset.mem_univ (fun _ : Fin (2 ^ 2 - (2 + 1)) ↦ (0 : ZMod 2)))
    · exact Finset.le_sup' (fun uTail ↦ absBlockProb erratumAddPrevLayers 2 bscQuarterChannel y
        (spliceTwo (by decide : 1 ≤ 2) (by decide : 2 < 2 ^ 2) (fun _ ↦ p) c d uTail))
        (Finset.mem_univ (fun _ : Fin (2 ^ 2 - (2 + 1)) ↦ (1 : ZMod 2)))

private theorem erratum_v2_le_pow4 (y : Fin (2 ^ 2) → ZMod 2) (p : Fin (2 - 1) → ZMod 2)
    (c d : ZMod 2) :
    approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
      (by decide) (by decide) (c, d) (y, p) ≤ (3 / 4 : ℝ) ^ 4 := by
  rw [approxDBISubchannel_def]
  refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
  rw [absBlockProb_def]; simpa using prod_bscQuarter_le Finset.univ _ _

private theorem erratum_v2_zero_const_pref (p c d : ZMod 2) :
    approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
      (by decide) (by decide) (c, d) (0, fun _ ↦ p) =
    max (bscQuarterChannel (p + c + d + 0) 0 * bscQuarterChannel (d + 0) 0 *
         bscQuarterChannel (c + 0) 0 * bscQuarterChannel 0 0)
        (bscQuarterChannel (p + c + d + 1) 0 * bscQuarterChannel (d + 1) 0 *
         bscQuarterChannel (c + 1) 0 * bscQuarterChannel 1 0) := by
  rw [erratum_v2_eval, erratum_blockProb_two, erratum_blockProb_two,
    (spliceTwo_four_eval p c d 0).1, (spliceTwo_four_eval p c d 0).2.1,
    (spliceTwo_four_eval p c d 0).2.2.1, (spliceTwo_four_eval p c d 0).2.2.2,
    (spliceTwo_four_eval p c d 1).1, (spliceTwo_four_eval p c d 1).2.1,
    (spliceTwo_four_eval p c d 1).2.2.1, (spliceTwo_four_eval p c d 1).2.2.2]
  rfl

private theorem erratum_v2_one_zero_pref_le (d : ZMod 2) :
    approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
      (by decide) (by decide) (1, d) (0, 0) ≤ (3 / 4 : ℝ) ^ 2 * (1 / 4) ^ 2 := by
  have h0eq : (0 : Fin (2 - 1) → ZMod 2) = fun _ ↦ 0 := rfl
  rw [h0eq, erratum_v2_zero_const_pref]
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
    (repeat first
      | rw [bscQuarterChannel_of_eq (by decide)]
      | rw [bscQuarterChannel_of_ne (by decide)]) <;>
    norm_num

private theorem erratum_v2_zero_one_pref_le (d : ZMod 2) :
    approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
      (by decide) (by decide) (0, d) (0, 1) ≤ (3 / 4 : ℝ) ^ 3 * (1 / 4) := by
  have h1eq : (1 : Fin (2 - 1) → ZMod 2) = fun _ ↦ 1 := by ext j; fin_cases j; rfl
  rw [h1eq, erratum_v2_zero_const_pref]
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
    (repeat first
      | rw [bscQuarterChannel_of_eq (by decide)]
      | rw [bscQuarterChannel_of_ne (by decide)]) <;>
    norm_num

private theorem dbiOriA_erratum_le {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 ≤ V u y) (y₁ y₂ : Y) (a b : ZMod 2) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁)
    (h₁ : ∀ d, V (a + b, d) y₁ ≤ B₁) (h₂ : ∀ d, V (b, d) y₂ ≤ B₂) :
    dbiOriA V (a, b) (y₁, y₂) ≤ B₁ * B₂ := by
  rw [dbiOriA_apply]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> exact mul_le_mul (h₁ _) (h₂ _) (hV _ _) hB₁

/-- Counterexample to Lemma 1 (`\label{lm:approx-channels}`, cases `(v)` and `(vi)`,
`arXiv:2601.10808v2`, `abs-decoding.tex:L418-425`): for $m = 3$ ($k = 2$), $i = 2$,
$\mathcal{I}_S^{(3)} = \emptyset$, $\mathcal{I}_A^{(3)} = \{2\}$, and a BSC with crossover $1/4$,
the printed hypotheses $2(i-1) \notin \mathcal{I}_S^{(3)}$ and
$2i, 2(i+1) \notin \mathcal{I}^{(3)}$ hold, yet $A_n(2i-2)$ adds input bit $u_{2i-1}$ into prefix
coordinate $\tilde{u}_{2i-2}$, so $\tilde{V}_3^{(3)}$ does not equal
$(\tilde{V}_2^{(2)})_{-1}^{(0)}$ for any choice of layer-2 prefixes `(p_o, p_e)`. -/
theorem lemma1_erratum_counterexample_add_prev :
    2 * (2 - 1) ∉ (erratumAddPrevLayers 3).swapSet ∧
    2 * 2 ∉ (erratumAddPrevLayers 3).allSet ∧
    2 * (2 + 1) ∉ (erratumAddPrevLayers 3).allSet ∧
    (approxDBISubchannel erratumAddPrevLayers 3 bscQuarterChannel 3
        (by decide) (by decide) (1, 0) (erratumY1, 0) ≠
      dbiOriA (approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
        (by decide) (by decide)) (1, 0)
        ((evenHalf erratumY1, 0), (oddHalf erratumY1, 0))) ∧
    (¬ ∃ (p_o p_e : Fin 1 → ZMod 2), ∀ (y : Fin (2 ^ 3) → ZMod 2) (ab : ZMod 2 × ZMod 2),
      approxDBISubchannel erratumAddPrevLayers 3 bscQuarterChannel 3
        (by decide) (by decide) ab (y, 0) =
        dbiOriA (approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
          (by decide) (by decide)) ab
          ((evenHalf y, p_o), (oddHalf y, p_e))) := by
  have hnot_swap : 2 * (2 - 1) ∉ (erratumAddPrevLayers 3).swapSet := by simp [erratumAddPrevLayers]
  have hnot_4 : 2 * 2 ∉ (erratumAddPrevLayers 3).allSet := by
    simp [erratumAddPrevLayers, ABSLayerSpec.allSet_def]
  have hnot_6 : 2 * (2 + 1) ∉ (erratumAddPrevLayers 3).allSet := by
    simp [erratumAddPrevLayers, ABSLayerSpec.allSet_def]
  have hnn : ∀ u out, 0 ≤ approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
      (by decide) (by decide) u out := fun u out ↦
    (approxDBISubchannel_pos erratumAddPrevLayers 2
      (fun x y ↦ by dsimp [bscQuarterChannel]; split_ifs <;> norm_num) 2 (by decide) (by decide)
      u out).le
  have hne_zero_pref :
      ∀ p_e : Fin 1 → ZMod 2,
        approxDBISubchannel erratumAddPrevLayers 3 bscQuarterChannel 3
          (by decide) (by decide) (1, 0) (erratumY1, 0) ≠
        dbiOriA (approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
          (by decide) (by decide)) (1, 0)
          ((evenHalf erratumY1, 0), (oddHalf erratumY1, p_e)) := by
    intro p_e h_eq
    have hlhs := erratum_lhs_at_one_zero_y1_ge
    rw [h_eq, evenHalf_erratumY1] at hlhs
    have hrhs :
        dbiOriA (approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
          (by decide) (by decide)) (1, 0) ((0, 0), (oddHalf erratumY1, p_e)) ≤
        ((3 / 4 : ℝ) ^ 2 * (1 / 4) ^ 2) * (3 / 4 : ℝ) ^ 4 :=
      dbiOriA_erratum_le hnn (0, 0) (oddHalf erratumY1, p_e) 1 0
        ((3 / 4 : ℝ) ^ 2 * (1 / 4) ^ 2) ((3 / 4 : ℝ) ^ 4) (by norm_num)
        (fun d ↦ erratum_v2_one_zero_pref_le d)
        (fun d ↦ erratum_v2_le_pow4 (oddHalf erratumY1) p_e 0 d)
    linarith [show ((3 / 4 : ℝ) ^ 2 * (1 / 4) ^ 2) * (3 / 4 : ℝ) ^ 4 < (3 / 4 : ℝ) ^ 7 * (1 / 4) by
      norm_num]
  refine ⟨hnot_swap, hnot_4, hnot_6, hne_zero_pref 0, ?_⟩
  rintro ⟨p_o, p_e, hall⟩
  have hp_o : p_o = 0 ∨ p_o = 1 := by
    rcases Fin.exists_fin_two.mp ⟨p_o 0, rfl⟩ with h | h
    · left; ext j; fin_cases j; exact h
    · right; ext j; fin_cases j; exact h
  rcases hp_o with rfl | rfl
  · exact hne_zero_pref p_e (hall erratumY1 (1, 0))
  · have h00 := hall 0 (0, 0)
    have hev0 : evenHalf (0 : Fin (2 ^ 3) → ZMod 2) = 0 := by ext j; simp
    have hod0 : oddHalf (0 : Fin (2 ^ 3) → ZMod 2) = 0 := by ext j; simp
    rw [erratum_lhs_at_zero_zero, hev0, hod0] at h00
    have hrhs :
        dbiOriA (approxDBISubchannel erratumAddPrevLayers 2 bscQuarterChannel 2
          (by decide) (by decide)) (0, 0) ((0, 1), (0, p_e)) ≤
        ((3 / 4 : ℝ) ^ 3 * (1 / 4)) * (3 / 4 : ℝ) ^ 4 :=
      dbiOriA_erratum_le hnn (0, 1) (0, p_e) 0 0
        ((3 / 4 : ℝ) ^ 3 * (1 / 4)) ((3 / 4 : ℝ) ^ 4) (by norm_num)
        (fun d ↦ erratum_v2_zero_one_pref_le d)
        (fun d ↦ erratum_v2_le_pow4 0 p_e 0 d)
    linarith [show ((3 / 4 : ℝ) ^ 3 * (1 / 4)) * (3 / 4 : ℝ) ^ 4 < (3 / 4 : ℝ) ^ 8 by norm_num]

end Papers.arxiv_2601_10808
