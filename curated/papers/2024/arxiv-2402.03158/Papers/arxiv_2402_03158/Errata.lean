module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael
   Mitzenmacher, Shay Vargaftik, "Optimal and Near-Optimal Adaptive Vector Quantization",
   arXiv:2402.03158 (v1), https://arxiv.org/abs/2402.03158v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03158.ApproximateQuiver
public import Papers.arxiv_2402_03158.AcceleratedQuiver
public import Papers.arxiv_2402_03158.WeightedQuiver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancy Counterexamples and Intended-Domain Suite

This module formalizes concrete counterexamples on `EuclideanSpace ℝ (Fin d)` documenting the
three statement discrepancies recorded for `neurips_2024.tex`
(`arXiv:2402.03158v1`), together with a non-degenerate joint instantiation suite exercising
QUIVER, Accelerated QUIVER, Approximate QUIVER, and Weighted QUIVER simultaneously, under
standard Lean axioms.

## Main declarations

* `dp_lower_bound_discrepancy`, `twoStep_dp_lower_bound_discrepancy`:
  strictly increasing vectors in `ℝ^4` and `ℝ^5` showing that restricting the 1-based transition
  index to `k ∈ {i, ..., j}` (rather than `k ∈ {i - 1, ..., j}` for single-step DP and
  `k ∈ {i - 2, ..., j}` for two-step DP) strictly overestimates `optMSE`.
* `literalFloorBucketIdx`, `literalFloorBucketIdx_def`, `apx_floor_bucketing_discrepancy`,
  `apx_base_row_index_discrepancy`:
  strictly increasing vectors in `ℝ^3` showing that floor bucketing `⌊(x - xMin X) / δ⌋` in the
  Approximate QUIVER preprocessing pass disagrees with cumulative grid moments and yields a
  negative prefix-formula value, and that base-row initialization `C_m[1, j]` disagrees with
  `optGridMSE`.
* `weighted_prefix_sign_discrepancy`:
  strictly increasing vector and positive weights in `ℝ^3` showing that the unnegated first term
  and `(x_j - x_k)` factor in the displayed weighted prefix formula disagree with `wIntervalCost`.
* `intended_domain_quiver_suite`:
  joint verification on a non-uniform strictly increasing vector in `ℝ^6` and strictly positive
  non-uniform weights in `ℝ^6` of exact optimality, traceback reconstruction, grid approximation,
  and SMAWK query bounds across all four algorithms.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`):
§2.3 (line 405), §5 (`\label{sec:accquiver}`, line 886), §6, Appendix A (Algorithm 3
`\label{alg:meta}`, lines 1288, 1294), Appendix E (`\label{app:apxquivPreprocessing}` lines
1402–1413 and Algorithm 4 `\label{alg:approxdp}` line 1426), and Appendix K
(`\label{app:weighted}`, lines 1889–1892).

## Formalization Notes

Provides machine-checked counterexamples on sorted `EuclideanSpace ℝ (Fin d)` carriers for the
three statement discrepancies summarized in `README.md#formalization-notes` (repaired in
`PrefixDP.lean`, `AcceleratedQuiver.lean`, `ApproximateQuiver.lean`, and `WeightedQuiver.lean`).
-/

public section

namespace Papers.arxiv_2402_03158

section RecurrenceLowerBoundDiscrepancy

private lemma strictMono_of_fin3 {X : EuclideanSpace ℝ (Fin 3)}
    (h01 : X 0 < X 1) (h12 : X 1 < X 2) : StrictMono X := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.reduceFinMk] at hij ⊢ <;>
    first | omega | linarith

private lemma strictMono_of_fin4 {X : EuclideanSpace ℝ (Fin 4)}
    (h01 : X 0 < X 1) (h12 : X 1 < X 2) (h23 : X 2 < X 3) : StrictMono X := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.reduceFinMk] at hij ⊢ <;>
    first | omega | linarith

private lemma strictMono_of_fin5 {X : EuclideanSpace ℝ (Fin 5)}
    (h01 : X 0 < X 1) (h12 : X 1 < X 2) (h23 : X 2 < X 3) (h34 : X 3 < X 4) : StrictMono X :=
  fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.reduceFinMk] at hij ⊢ <;>
      first | omega | linarith

private lemma intervalCost_pair {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    intervalCost X k (k + 2) =
      (xAt X (k + 2) - xAt X (k + 1)) * (xAt X (k + 1) - xAt X k) := by
  rw [intervalCost_eq_Ioc X (Nat.le_add_right k 2)]
  have hIoc : Finset.Ioc k (k + 2) = {k + 1, k + 2} := by
    ext ℓ; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIoc, Finset.sum_pair (by omega)]; ring

/-- Counterexample to the 1-based lower index bound `k ∈ {i, ..., j}` in the single-step DP
recurrence: on the strictly increasing vector `X = (0, 5, 6, 7) ∈ ℝ^4` at budget `s = 3` and
0-based `j = 3` (1-based `j = 4`), `optMSE X 3 = 1` (attained by `{0, 5, 7}` via 0-based `k = 1`,
i.e. 1-based `k = 2 = i - 1`), whereas minimizing over 0-based `k ∈ {2, 3}` (1-based `k ∈ {3, 4}`)
yields `5`. -/
theorem dp_lower_bound_discrepancy :
    let X : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 5, 6, 7]
    StrictMono X ∧
      asqMSE {0, 5, 7} X = 1 ∧
      optMSE X 3 = 1 ∧
      (Finset.Icc 2 3).inf' (Finset.nonempty_Icc.mpr (Nat.le_succ 2))
          (fun k ↦ dpMSE X 2 k + intervalCost X k 3) = 5 ∧
      optMSE X 3 <
        (Finset.Icc 2 3).inf' (Finset.nonempty_Icc.mpr (Nat.le_succ 2))
          (fun k ↦ dpMSE X 2 k + intervalCost X k 3) := by
  intro X
  have hx0 : X 0 = 0 := rfl; have hx1 : X 1 = 5 := rfl
  have hx2 : X 2 = 6 := rfl; have hx3 : X 3 = 7 := rfl
  have xa0 : xAt X 0 = 0 := by rw [xAt_of_lt X (by decide : 0 < 4)]; rfl
  have xa1 : xAt X 1 = 5 := by rw [xAt_of_lt X (by decide : 1 < 4)]; rfl
  have xa2 : xAt X 2 = 6 := by rw [xAt_of_lt X (by decide : 2 < 4)]; rfl
  have xa3 : xAt X 3 = 7 := by rw [xAt_of_lt X (by decide : 3 < 4)]; rfl
  have hSM : StrictMono X := strictMono_of_fin4 (by norm_num [hx0, hx1])
    (by norm_num [hx1, hx2]) (by norm_num [hx2, hx3])
  have hc02 : intervalCost X 0 2 = 5 := by rw [intervalCost_pair X 0, xa0, xa1, xa2]; norm_num
  have hc13 : intervalCost X 1 3 = 1 := by rw [intervalCost_pair X 1, xa1, xa2, xa3]; norm_num
  have hc03 : intervalCost X 0 3 = 16 := by
    rw [intervalCost_eq_Ioc X (Nat.zero_le 3), show Finset.Ioc 0 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, xa0, xa1, xa2, xa3]; norm_num
  have hmse_set : asqMSE ({0, 5, 7} : Finset ℝ) X = 1 := by
    let Q : Finset ℝ := {0, 5, 7}
    change asqMSE Q X = 1
    rw [asqMSE_def, Fin.sum_univ_four, hx0, hx1, hx2, hx3]
    have ⟨h0Q, h5Q, h7Q⟩ : (0 : ℝ) ∈ Q ∧ (5 : ℝ) ∈ Q ∧ (7 : ℝ) ∈ Q := by simp [Q]
    have hlow6 : lowerQuant Q 6 = 5 := le_antisymm (by
      have hm := lowerQuant_mem (Q := Q) (x := 6) ⟨5, h5Q, by norm_num⟩
      have hle := lowerQuant_le (Q := Q) (x := 6) ⟨5, h5Q, by norm_num⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> linarith) (le_lowerQuant h5Q (by norm_num))
    have hupp6 : upperQuant Q 6 = 7 := le_antisymm (upperQuant_le h7Q (by norm_num)) (by
      have hm := upperQuant_mem (Q := Q) (x := 6) ⟨7, h7Q, by norm_num⟩
      have hge := le_upperQuant (Q := Q) (x := 6) ⟨7, h7Q, by norm_num⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> linarith)
    simp only [lowerQuant_eq_self h0Q, upperQuant_eq_self h0Q, lowerQuant_eq_self h5Q,
      upperQuant_eq_self h5Q, lowerQuant_eq_self h7Q, upperQuant_eq_self h7Q, hlow6, hupp6]
    norm_num
  have hopt : optMSE X 3 = 1 := by
    rw [← dpMSE_eq_optMSE (by decide : 0 < 4) hSM.monotone (by decide : 2 ≤ 3)]
    change dpMSE X 3 3 = 1
    rw [dpMSE_succ_eq_inf' X (le_rfl : 2 ≤ 2) 3]
    refine le_antisymm
      ((Finset.inf'_le _ (by decide : 1 ∈ Finset.Icc 0 3)).trans
        (by rw [dpMSE_two, intervalCost_step_zero, hc13]; norm_num))
      ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [dpMSE_two, intervalCost_self, intervalCost_step_zero, hc02, hc13, hc03] <;>
      norm_num
  have hlit : (Finset.Icc 2 3).inf' (Finset.nonempty_Icc.mpr (Nat.le_succ 2))
      (fun k ↦ dpMSE X 2 k + intervalCost X k 3) = 5 := by
    refine le_antisymm
      ((Finset.inf'_le _ (by decide : 2 ∈ Finset.Icc 2 3)).trans
        (by rw [dpMSE_two, hc02, intervalCost_step_zero]; norm_num))
      ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;>
      simp only [dpMSE_two, intervalCost_self, intervalCost_step_zero, hc02, hc03] <;> norm_num
  exact ⟨hSM, hmse_set, hopt, hlit, by linarith⟩

/-- Counterexample to the 1-based lower index bound `k ∈ {i, ..., j}` in the two-step DP
recurrence: on the strictly increasing vector `X = (0, 5, 6, 7, 8) ∈ ℝ^5` at budget `s = 4` and
0-based `j = 4` (1-based `j = 5`), `optMSE X 4 = 1` (attained at 0-based `k = 1`, i.e. 1-based
`k = 2 = i - 2`), whereas minimizing over 0-based `k ∈ {3, 4}` (1-based `k ∈ {4, 5}`) yields
`16`. -/
theorem twoStep_dp_lower_bound_discrepancy :
    let X : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 5, 6, 7, 8]
    StrictMono X ∧
      optMSE X 4 = 1 ∧
      (Finset.Icc 3 4).inf' (Finset.nonempty_Icc.mpr (Nat.le_succ 3))
          (fun k ↦ dpMSE X 2 k + twoStepCost X k 4) = 16 ∧
      optMSE X 4 <
        (Finset.Icc 3 4).inf' (Finset.nonempty_Icc.mpr (Nat.le_succ 3))
          (fun k ↦ dpMSE X 2 k + twoStepCost X k 4) := by
  intro X
  have hx0 : X 0 = 0 := rfl; have hx1 : X 1 = 5 := rfl; have hx2 : X 2 = 6 := rfl
  have hx3 : X 3 = 7 := rfl; have hx4 : X 4 = 8 := rfl
  have xa0 : xAt X 0 = 0 := by rw [xAt_of_lt X (by decide : 0 < 5)]; rfl
  have xa1 : xAt X 1 = 5 := by rw [xAt_of_lt X (by decide : 1 < 5)]; rfl
  have xa2 : xAt X 2 = 6 := by rw [xAt_of_lt X (by decide : 2 < 5)]; rfl
  have xa3 : xAt X 3 = 7 := by rw [xAt_of_lt X (by decide : 3 < 5)]; rfl
  have xa4 : xAt X 4 = 8 := by rw [xAt_of_lt X (by decide : 4 < 5)]; rfl
  have hSM : StrictMono X := strictMono_of_fin5 (by norm_num [hx0, hx1])
    (by norm_num [hx1, hx2]) (by norm_num [hx2, hx3]) (by norm_num [hx3, hx4])
  have hc02 : intervalCost X 0 2 = 5 := by rw [intervalCost_pair X 0, xa0, xa1, xa2]; norm_num
  have hc13 : intervalCost X 1 3 = 1 := by rw [intervalCost_pair X 1, xa1, xa2, xa3]; norm_num
  have hc24 : intervalCost X 2 4 = 1 := by rw [intervalCost_pair X 2, xa2, xa3, xa4]; norm_num
  have hc03 : intervalCost X 0 3 = 16 := by
    rw [intervalCost_eq_Ioc X (Nat.zero_le 3), show Finset.Ioc 0 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, xa0, xa1, xa2, xa3]; norm_num
  have hc14 : intervalCost X 1 4 = 4 := by
    rw [intervalCost_eq_Ioc X (by decide : 1 ≤ 4), show Finset.Ioc 1 4 = {2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, xa1, xa2, xa3, xa4]; norm_num
  have hc04 : intervalCost X 0 4 = 34 := by
    rw [intervalCost_eq_Ioc X (Nat.zero_le 4), show Finset.Ioc 0 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, xa0, xa1, xa2, xa3, xa4]
    norm_num
  have ht34 : twoStepCost X 3 4 = 0 := le_antisymm
    ((twoStepCost_le X le_rfl (Nat.le_succ 3)).trans (by simp))
    (twoStepCost_nonneg hSM.monotone (by decide : 4 < 5))
  have ht14 : twoStepCost X 1 4 = 1 := by
    refine le_antisymm ((twoStepCost_le X (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)).trans
      (by rw [intervalCost_step_zero, hc24]; norm_num)) ?_
    rw [twoStepCost_of_le X (by decide : 1 ≤ 4)]
    refine (Finset.le_inf'_iff _ _).mpr fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl <;>
      simp only [intervalCost_self, intervalCost_step_zero, hc13, hc24, hc14] <;> norm_num
  have ht04_ge : 1 ≤ twoStepCost X 0 4 := by
    rw [twoStepCost_of_le X (Nat.zero_le 4)]
    refine (Finset.le_inf'_iff _ _).mpr fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp only [intervalCost_self, intervalCost_step_zero, hc02, hc24, hc03, hc14, hc04] <;>
      norm_num
  have hopt : optMSE X 4 = 1 := by
    rw [← dpMSE_eq_optMSE (by decide : 0 < 5) hSM.monotone (by decide : 2 ≤ 4)]
    change dpMSE X 4 4 = 1
    rw [dpMSE_add_two_eq_inf' X (le_rfl : 2 ≤ 2) 4]
    refine le_antisymm
      ((Finset.inf'_le _ (by decide : 1 ∈ Finset.Icc 0 4)).trans
        (by rw [dpMSE_two, intervalCost_step_zero, ht14]; norm_num))
      ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [dpMSE_two, intervalCost_self]; linarith
    · rw [dpMSE_two, intervalCost_step_zero, ht14]; norm_num
    · rw [dpMSE_two, hc02]
      linarith [twoStepCost_nonneg hSM.monotone (k := 2) (by decide : 4 < 5)]
    · rw [dpMSE_two, hc03, ht34]; norm_num
    · rw [dpMSE_two, hc04, twoStepCost_self]; norm_num
  have hlit : (Finset.Icc 3 4).inf' (Finset.nonempty_Icc.mpr (Nat.le_succ 3))
      (fun k ↦ dpMSE X 2 k + twoStepCost X k 4) = 16 := by
    refine le_antisymm
      ((Finset.inf'_le _ (by decide : 3 ∈ Finset.Icc 3 4)).trans
        (by rw [dpMSE_two, hc03, ht34]; norm_num))
      ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl <;>
      simp only [dpMSE_two, hc03, hc04, ht34, twoStepCost_self] <;> norm_num
  exact ⟨hSM, hopt, hlit, by linarith⟩

end RecurrenceLowerBoundDiscrepancy

section ApproximateGridPreprocessingDiscrepancy

/-- Literal floor-based bucket index `⌊(x - xMin X) / δ⌋` from the unedited Approximate QUIVER
preprocessing formula. -/
noncomputable def literalFloorBucketIdx {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (x : ℝ) : ℕ :=
  Nat.floor ((x - xMin X) / gridStep X m)

theorem literalFloorBucketIdx_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) (x : ℝ) :
    literalFloorBucketIdx X m x = Nat.floor ((x - xMin X) / gridStep X m) := by
  rfl

/-- Counterexample to floor-based bucketing in Approximate QUIVER preprocessing: on
`X = (0, 3/2, 2) ∈ ℝ^3` with `m = 2` (`δ = 1`, `s_0 = 0, s_1 = 1, s_2 = 2`), summing floor-bucket
counts over `r ∈ {1, 2}` omits `X 0 = 0` (`2 ≠ 3 = apxCount X 2 2`), summing over `r ∈ {0, 1}`
overcounts `[s_0, s_1]` (`2 ≠ 1 = apxCount X 2 1`), summing floor-bucket first moments over either
`r ∈ {1}` or `r ∈ {0, 1}` includes `X 1 = 3/2 > s_1` (`3/2 ≠ 0 = apxSum X 2 1`), and substituting
bucket-`1` floor moments into the prefix formula for `C_m[0, 1]` yields `-3/4 < 0 =
gridCost X 2 0 1`. -/
theorem apx_floor_bucketing_discrepancy :
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3 / 2, 2]
    StrictMono X ∧
      ((∑ r ∈ Finset.Icc 1 2, ∑ i : Fin 3,
          if literalFloorBucketIdx X 2 (X i) = r then (1 : ℝ) else 0) = 2 ∧
        apxCount X 2 2 = 3 ∧
        (∑ r ∈ Finset.Icc 0 1, ∑ i : Fin 3,
          if literalFloorBucketIdx X 2 (X i) = r then (1 : ℝ) else 0) = 2 ∧
        apxCount X 2 1 = 1) ∧
      ((∑ r ∈ Finset.Icc 1 1, ∑ i : Fin 3,
          if literalFloorBucketIdx X 2 (X i) = r then X i else 0) = 3 / 2 ∧
        (∑ r ∈ Finset.Icc 0 1, ∑ i : Fin 3,
          if literalFloorBucketIdx X 2 (X i) = r then X i else 0) = 3 / 2 ∧
        apxSum X 2 1 = 0) ∧
      gridCost X 2 0 1 = 0 ∧
      (let dCount : ℝ := ∑ i : Fin 3, if literalFloorBucketIdx X 2 (X i) = 1 then 1 else 0;
       let dSum : ℝ := ∑ i : Fin 3, if literalFloorBucketIdx X 2 (X i) = 1 then X i else 0;
       let dSqSum : ℝ := ∑ i : Fin 3, if literalFloorBucketIdx X 2 (X i) = 1 then X i ^ 2 else 0;
       -(gridPoint X 2 1 * gridPoint X 2 0 * dCount) +
          (gridPoint X 2 1 + gridPoint X 2 0) * dSum - dSqSum = -3 / 4) := by
  intro X
  have hx0 : X 0 = 0 := rfl; have hx1 : X 1 = 3 / 2 := rfl; have hx2 : X 2 = 2 := rfl
  have hSM : StrictMono X := strictMono_of_fin3 (by norm_num [hx0, hx1]) (by norm_num [hx1, hx2])
  have hMin : xMin X = 0 := by
    rw [xMin_eq_xAt_zero (by decide : 0 < 3) hSM.monotone, xAt_of_lt X (by decide : 0 < 3)]; rfl
  have hMax : xMax X = 2 := by
    rw [xMax_eq_xAt_last (by decide : 0 < 3) hSM.monotone, xAt_of_lt X (by decide : 2 < 3)]; rfl
  have hStep : gridStep X 2 = 1 := by rw [gridStep_def, hMin, hMax]; norm_num
  have hs0 : gridPoint X 2 0 = 0 := by rw [gridPoint_zero, hMin]
  have hs1 : gridPoint X 2 1 = 1 := by rw [gridPoint_def, hMin, hStep]; norm_num
  have hs2 : gridPoint X 2 2 = 2 := by rw [gridPoint_last X (by decide : 0 < 2), hMax]
  have hb0 : literalFloorBucketIdx X 2 0 = 0 := by rw [literalFloorBucketIdx_def, hMin, hStep]; simp
  have hb1 : literalFloorBucketIdx X 2 (3 / 2) = 1 := by
    rw [literalFloorBucketIdx_def, hMin, hStep]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hb2 : literalFloorBucketIdx X 2 2 = 2 := by
    rw [literalFloorBucketIdx_def, hMin, hStep]; norm_num
  refine ⟨hSM, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    simp only [Fin.sum_univ_three, hx0, hx1, hx2, hb0, hb1, hb2]; norm_num
  · rw [apxCount_def, Fin.sum_univ_three, hs2, hx0, hx1, hx2]; norm_num
  · rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
    simp only [Fin.sum_univ_three, hx0, hx1, hx2, hb0, hb1, hb2]; norm_num
  · rw [apxCount_def, Fin.sum_univ_three, hs1, hx0, hx1, hx2]; norm_num
  · rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide]
    simp only [Fin.sum_univ_three, hx0, hx1, hx2, hb0, hb1, hb2]; norm_num
  · rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
    simp only [Fin.sum_univ_three, hx0, hx1, hx2, hb0, hb1, hb2]; norm_num
  · rw [apxSum_def, Fin.sum_univ_three, hs1, hx0, hx1, hx2]; norm_num
  · rw [gridCost_def, Fin.sum_univ_three, hs0, hs1, hx0, hx1, hx2]; norm_num
  · dsimp only; simp only [Fin.sum_univ_three, hs0, hs1, hx0, hx1, hx2, hb0, hb1, hb2]; norm_num

/-- Counterexample to the base-row initialization `DP[2, j] = C_m[1, j]` in Approximate QUIVER:
on `X = (0, 1/2, 2) ∈ ℝ^3` with `m = 2` (`s_0 = 0, s_1 = 1, s_2 = 2`) and `s = 2`,
`gridCost X 2 1 2 = 0` omits `X 1 = 1/2 ∈ (s_0, s_1)`, whereas the optimal 2-point grid MSE is
`optGridMSE X 2 2 = 3/4` (`gridCost X 2 0 2`). -/
theorem apx_base_row_index_discrepancy :
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 2, 2]
    StrictMono X ∧
      gridCost X 2 1 2 = 0 ∧
      optGridMSE X 2 2 = 3 / 4 ∧
      gridCost X 2 1 2 ≠ optGridMSE X 2 2 := by
  intro X
  have hx0 : X 0 = 0 := rfl; have hx1 : X 1 = 1 / 2 := rfl; have hx2 : X 2 = 2 := rfl
  have hSM : StrictMono X := strictMono_of_fin3 (by norm_num [hx0, hx1]) (by norm_num [hx1, hx2])
  have hMin : xMin X = 0 := by
    rw [xMin_eq_xAt_zero (by decide : 0 < 3) hSM.monotone, xAt_of_lt X (by decide : 0 < 3)]; rfl
  have hMax : xMax X = 2 := by
    rw [xMax_eq_xAt_last (by decide : 0 < 3) hSM.monotone, xAt_of_lt X (by decide : 2 < 3)]; rfl
  have hStep : gridStep X 2 = 1 := by rw [gridStep_def, hMin, hMax]; norm_num
  have hs0 : gridPoint X 2 0 = 0 := by rw [gridPoint_zero, hMin]
  have hs1 : gridPoint X 2 1 = 1 := by rw [gridPoint_def, hMin, hStep]; norm_num
  have hs2 : gridPoint X 2 2 = 2 := by rw [gridPoint_last X (by decide : 0 < 2), hMax]
  have hc12 : gridCost X 2 1 2 = 0 := by
    rw [gridCost_def, Fin.sum_univ_three, hs1, hs2, hx0, hx1, hx2]; norm_num
  have hc02 : gridCost X 2 0 2 = 3 / 4 := by
    rw [gridCost_def, Fin.sum_univ_three, hs0, hs2, hx0, hx1, hx2]; norm_num
  have hopt : optGridMSE X 2 2 = 3 / 4 := by
    rw [← apxDP_eq_optGridMSE X (by decide : 0 < 2) (by decide : 2 ≤ 2), apxDP_two, hc02]
  exact ⟨hSM, hc12, hopt, by linarith⟩

end ApproximateGridPreprocessingDiscrepancy

section WeightedPrefixFormulaDiscrepancy

/-- Counterexample to the sign convention in the displayed weighted prefix-sum formula: on
`X = (1, 2, 3) ∈ ℝ^3` with strictly positive weights `W = (1, 1, 1) ∈ ℝ^3` at `(k, j) = (0, 2)`,
`wIntervalCost X W 0 2 = 1`, whereas
`x_j x_k (α_j - α_k) + (x_j - x_k)(β_j - β_k) - (γ_j - γ_k)` evaluates to `3`. -/
theorem weighted_prefix_sign_discrepancy :
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
    let W : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    StrictMono X ∧
      (∀ i : Fin 3, 0 < W i) ∧
      wIntervalCost X W 0 2 = 1 ∧
      xAt X 2 * xAt X 0 * (wPrefWeight W 2 - wPrefWeight W 0) +
          (xAt X 2 - xAt X 0) * (wPrefSum X W 2 - wPrefSum X W 0) -
          (wPrefSqSum X W 2 - wPrefSqSum X W 0) = 3 ∧
      wIntervalCost X W 0 2 ≠
        xAt X 2 * xAt X 0 * (wPrefWeight W 2 - wPrefWeight W 0) +
          (xAt X 2 - xAt X 0) * (wPrefSum X W 2 - wPrefSum X W 0) -
          (wPrefSqSum X W 2 - wPrefSqSum X W 0) := by
  intro X W
  have hx0 : X 0 = 1 := rfl; have hx1 : X 1 = 2 := rfl; have hx2 : X 2 = 3 := rfl
  have hw0 : W 0 = 1 := rfl; have hw1 : W 1 = 1 := rfl; have hw2 : W 2 = 1 := rfl
  have xa0 : xAt X 0 = 1 := by rw [xAt_of_lt X (by decide : 0 < 3)]; rfl
  have xa1 : xAt X 1 = 2 := by rw [xAt_of_lt X (by decide : 1 < 3)]; rfl
  have xa2 : xAt X 2 = 3 := by rw [xAt_of_lt X (by decide : 2 < 3)]; rfl
  have wa1 : wAt W 1 = 1 := by rw [wAt_of_lt W (by decide : 1 < 3)]; rfl
  have wa2 : wAt W 2 = 1 := by rw [wAt_of_lt W (by decide : 2 < 3)]; rfl
  have hSM : StrictMono X := strictMono_of_fin3 (by norm_num [hx0, hx1]) (by norm_num [hx1, hx2])
  have hWpos : ∀ i : Fin 3, 0 < W i := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hw0, hw1, hw2] <;>
      norm_num
  have hcost : wIntervalCost X W 0 2 = 1 := by
    rw [wIntervalCost_eq_Ioc X W (Nat.zero_le 2), show Finset.Ioc 0 2 = {1, 2} by decide]
    simp only [Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, xa0, xa1, xa2, wa1, wa2]; norm_num
  have hlit : xAt X 2 * xAt X 0 * (wPrefWeight W 2 - wPrefWeight W 0) +
      (xAt X 2 - xAt X 0) * (wPrefSum X W 2 - wPrefSum X W 0) -
      (wPrefSqSum X W 2 - wPrefSqSum X W 0) = 3 := by
    simp only [wPrefWeight_def, wPrefSum_def, wPrefSqSum_def, Fin.sum_univ_three,
      Fin.val_zero, Fin.val_one, Fin.val_two, xa0, xa2, hx0, hx1, hx2, hw0, hw1, hw2]
    norm_num
  exact ⟨hSM, hWpos, hcost, hlit, by linarith⟩

end WeightedPrefixFormulaDiscrepancy

section IntendedDomainSuite

/-- Joint non-degenerate instantiation on `X = (0, 1, 3, 6, 10, 15) ∈ ℝ^6` and strictly positive
non-uniform weights `W = (1, 2, 1, 3, 2, 1) ∈ ℝ^6` with `s = 4` and `m = 4`, simultaneously
verifying QUIVER, Accelerated QUIVER, Approximate QUIVER (`2s - 2 = 6` grid levels), Weighted
QUIVER, and their SMAWK transition-matrix query bounds. -/
theorem intended_domain_quiver_suite :
    let X : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 1, 3, 6, 10, 15]
    let W : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 2, 1, 3, 2, 1]
    (StrictMono X ∧ ∀ i : Fin 6, 0 < W i) ∧
      (quiverDP X 4 5 = optMSE X 4 ∧ asqMSE (quiverTrace X 4 5) X = optMSE X 4) ∧
      (accQuiverDP X false 1 5 = optMSE X 4 ∧ asqMSE (accQuiverTrace X 4 5) X = optMSE X 4) ∧
      (apxQuiverTrace X 4 6 4 ⊆ gridSet X 4 ∧
        asqMSE (apxQuiverTrace X 4 6 4) X ≤
          optMSE X 4 + 6 * (xMax X - xMin X) ^ 2 / (4 * 4 ^ 2)) ∧
      (wQuiverDP X W 4 5 = weightedOptMSE X W 4 ∧
        weightedAsqMSE (wQuiverTrace X W 4 5) X W = weightedOptMSE X W 4) ∧
      (quiverQueries X 4 ≤ 24 * 6 * 2 ∧ accQuiverQueries X 4 ≤ 24 * 6 * 1) := by
  intro X W
  have hx0 : X 0 = 0 := rfl; have hx1 : X 1 = 1 := rfl; have hx2 : X 2 = 3 := rfl
  have hx3 : X 3 = 6 := rfl; have hx4 : X 4 = 10 := rfl; have hx5 : X 5 = 15 := rfl
  have hw0 : W 0 = 1 := rfl; have hw1 : W 1 = 2 := rfl; have hw2 : W 2 = 1 := rfl
  have hw3 : W 3 = 3 := rfl; have hw4 : W 4 = 2 := rfl; have hw5 : W 5 = 1 := rfl
  have hSM : StrictMono X := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hx0, hx1, hx2, hx3, hx4, hx5] at hij ⊢ <;>
      first | omega | norm_num
  have hWpos : ∀ i : Fin 6, 0 < W i := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      hw0, hw1, hw2, hw3, hw4, hw5] <;> norm_num
  have hW0 : ∀ i : Fin 6, 0 ≤ W i := fun i ↦ (hWpos i).le
  have ⟨hd, hs, hm⟩ : 0 < 6 ∧ 2 ≤ 4 ∧ 0 < 4 := by decide
  refine ⟨⟨hSM, hWpos⟩,
    ⟨quiverDP_eq_optMSE hd hSM.monotone hs, (quiverTrace_correct hd hSM.monotone hs).2.2.2⟩,
    ⟨accQuiverDP_eq_optMSE hd hSM.monotone hs, (accQuiverTrace_correct hd hSM.monotone hs).2.2.2⟩,
    ⟨(apxQuiverTrace_correct X hm (by decide : 2 ≤ 6)).1,
      by simpa using (apxQuiverTrace_mse_le X hm hs).1⟩,
    ⟨wQuiverDP_eq_weightedOptMSE hd hSM.monotone hW0 hs,
      (wQuiverTrace_correct hd hSM.monotone hW0 hs).2.2.2⟩,
    ⟨quiverQueries_le hd hSM.monotone hs, accQuiverQueries_le hd hSM.monotone hs⟩⟩

end IntendedDomainSuite

end Papers.arxiv_2402_03158

end
