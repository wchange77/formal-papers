module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcelo Antônio Mendes Bastos, Humberto Brandão César de Oliveira, and Cristiano Arbex Valle,
"Ensemble pruning via an integer programming approach with diversity constraints",
arXiv:2205.01088 (v1), https://arxiv.org/abs/2205.01088. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2205_01088.Formulation
public import Papers.arxiv_2205_01088.Objectives
public import Papers.arxiv_2205_01088.Diversity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Joint Non-Vacuity Witnesses, and Counterexamples

This module provides concrete, machine-checked instantiations and counterexamples for
Marcelo Antônio Mendes Bastos, Humberto Brandão César de Oliveira, and Cristiano Arbex Valle,
*"Ensemble pruning via an integer programming approach with diversity constraints"*
(`arXiv:2205.01088v1`).

## Main declarations

- **Section 4 worked Pairwise Failure Crediting example (`main.tex`, line 194)**:
  - `fpWorkedFirst`, `fpWorkedSecond`, `hammingDist_fpWorked`, `failureCount_fpWorked`, and
    `failureCredit_fpWorked`: verifies that `{0011011101}` and `{0110001110}` have Hamming distance
    `5`, total failures `9`, and failure credit `5 / 9`.
- **Non-degenerate imbalanced ensemble pruning witness (`K = 4, N₁ = 2, N₀ = 3`)**:
  - `witnessB`, `witnessA`, `witnessX`, `witnessY`, `witnessAssignment`: concrete `4`-classifier
    ensemble on an imbalanced `5`-sample dataset (`θ = 2 / 5`) pruned to `3` classifiers
    (`S = {0, 1, 2}`) with threshold `L = 1`.
  - `isF3Feasible_witness`, `isF2Feasible_witness`, `isF1Feasible_witness`,
    `isF3RepairedFeasible_witness`, `isF2RepairedFeasible_witness`,
    `isReducedAccuracyFeasible_witnessAssignment`, `isReducedRecallFeasible_witnessAssignment`:
    joint satisfiability of literal and repaired **F3**, **F2**, **F1**, and reduced formulations.
  - `pfcMinFull_witness_pos`, `pfcMinFull_lt_pfcAvgFull_witness`,
    `confusionCounts_witnessAssignment`, `toConfusionMatrix_witnessAssignment`,
    `accuracy_witnessAssignment`, `recallScore_witnessAssignment`,
    `balancedAccuracy_witnessAssignment`, `evalWeights_thetaWeights_witnessAssignment`:
    separated diversity thresholds `0 < PFC_{min} = 7 / 9 < 8 / 9 = PFC_{avg}` and `100%`
    confusion-matrix performance (`⟨2, 0, 0, 3⟩`).
  - `isMaxOn_balancedAccuracy_witnessAssignment`, `isMaxOn_thetaWeights_witnessAssignment`,
    `isMaxOn_accuracyWeights_witnessAssignment`, `isMaxOn_accuracyWeights_F3_witness`,
    `isMaxOn_recallWeights_witnessAssignment`: global optimality across Balanced Accuracy,
    $\theta$-weights (Theorem 1), Accuracy (including **F3**), and Recall.
- **Boundary counterexample for `\eqref{mi5}` at `L = K` (and `L = S = K`)**:
  - `counterB`, `counterA`, `not_isLiteralIPFeasible_at_threshold_eq_K`,
    `existsUnique_isIPFeasible_at_threshold_eq_K`,
    `not_isLiteralIPFeasible_canonicalAssignment_at_threshold_eq_K`,
    `existsUnique_isIPFeasible_at_threshold_eq_K_and_selectedCount_eq_K`: demonstrates on
    `K = 2, N₁ = 1, N₀ = 1` that even when `L = S = K`, if a negative sample receives `0` positive
    votes, literal `\eqref{mi5}` is unsatisfiable whereas repaired Big-$M = K + 1$ admits a unique
    feasible assignment.
- **Counterexample to the `PFC_k = 1` prose remark (`main.tex`, line 203)**:
  - `pfcCounterB`, `pfcCounterA`, `isBinaryMatrix_pfcCounterB`, `isBinaryMatrix_pfcCounterA`,
    `individualPFC_pfcCounter_zero`, `exists_individualPFC_eq_one_counterexample`: exhibits a
    `3`-classifier ensemble on `3` samples where every classifier makes a positive number of errors
    and classifier `0` attains `PFC_0 = 1`, yet classifier `0` agrees with classifier `1` on a
    data point and classifiers `1` and `2` are distinct.

## Source correspondence

- Section 3, Equation `\eqref{mi5}` (`main.tex`, line 161).
- Section 4, worked failure-credit example (`main.tex`, line 194) and
  `PFC_k = 1` remark (`main.tex`, line 203).
- Section 5.2 and Section 5.3: joint
  feasibility and global optimality on an imbalanced binary classification instance.

## Formalization notes

- As detailed in `Papers/arxiv_2205_01088/README.md` (`## Formalization Notes`):
  1. Equation `\eqref{mi5}` (`main.tex`, line 161) uses Big-$M$ constant $K$ instead of $K + 1$,
     causing infeasibility at `L = K` (even when `L = S = K`) whenever a negative sample gets `0`
     positive votes (`not_isLiteralIPFeasible_at_threshold_eq_K`,
     `existsUnique_isIPFeasible_at_threshold_eq_K_and_selectedCount_eq_K`).
  2. The prose remark in Section 4 (`main.tex`, line 203) claiming that `PFC_k = 1` implies
     classifier `k` differs from every other classifier on all samples and that all other
     classifiers are identical is false (`exists_individualPFC_eq_one_counterexample`), since
     `FC_{kl} = 1` only requires disjoint failure sets rather than disjoint predictions.
-/

public section

namespace Papers.arxiv_2205_01088

open Optimization

/-! ### Section 4 worked Failure Credit example (`5 / 9`) -/

section WorkedExample

/-- First binary failure pattern `{0011011101}` from Section 4 (`main.tex`, line 194). -/
def fpWorkedFirst : Fin 10 → Bool :=
  ![false, false, true, true, false, true, true, true, false, true]

/-- Second binary failure pattern `{0110001110}` from Section 4 (`main.tex`, line 194). -/
def fpWorkedSecond : Fin 10 → Bool :=
  ![false, true, true, false, false, false, true, true, true, false]

/-- Hamming distance between `fpWorkedFirst` and `fpWorkedSecond` equals `5`. -/
theorem hammingDist_fpWorked : hammingDist fpWorkedFirst fpWorkedSecond = 5 := by
  decide

/-- Total number of failures across `fpWorkedFirst` and `fpWorkedSecond` equals `9`. -/
theorem failureCount_fpWorked :
    failureCount fpWorkedFirst + failureCount fpWorkedSecond = 9 := by
  rw [failureCount_def, failureCount_def]
  decide

/-- Pairwise Failure Credit between `fpWorkedFirst` and `fpWorkedSecond` equals `5 / 9`. -/
theorem failureCredit_fpWorked :
    failureCredit fpWorkedFirst fpWorkedSecond = 5 / 9 := by
  rw [failureCredit_def, hammingDist_fpWorked, failureCount_fpWorked]
  norm_num

end WorkedExample

/-! ### Non-degenerate joint witness (`K = 4, N₁ = 2, N₀ = 3`) -/

section JointWitness

/-- Positive-class correctness matrix `B` (`2 × 4`) for the non-degenerate witness: classifiers `0`
and `3` err on positive sample `1`, while classifiers `1` and `2` classify both positive samples
correctly. -/
def witnessB : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i k ↦ if i.val = 1 ∧ (k.val = 0 ∨ k.val = 3) then 0 else 1

/-- Negative-class error matrix `A` (`3 × 4`) for the non-degenerate witness: classifiers `1`, `2`,
and `3` err on negative samples `0`, `1`, and `2` respectively, while classifier `0` classifies all
negative samples correctly. -/
def witnessA : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun j k ↦
    if (j.val = 0 ∧ k.val = 1) ∨ (j.val = 1 ∧ k.val = 2) ∨ (j.val = 2 ∧ k.val = 3) then 1 else 0

/-- Pruned sub-ensemble selector `x = (1, 1, 1, 0)` choosing classifiers `{0, 1, 2}` out of `4`. -/
def witnessX : Fin 4 → ℝ :=
  fun k ↦ if k.val < 3 then 1 else 0

/-- Pairwise product variables `y_{kl} = x_k x_l` for `witnessX`. -/
def witnessY : Fin 4 → Fin 4 → ℝ :=
  fun k l ↦ if k.val < 3 ∧ l.val < 3 then 1 else 0

/-- Canonical confusion-matrix assignment for `(witnessB, witnessA, witnessX)` at threshold
`L = 1`. -/
noncomputable def witnessAssignment : ConfusionAssignment 2 3 4 :=
  canonicalAssignment witnessB witnessA witnessX 1

/-- Every entry of `witnessB` lies in `{0, 1}`. -/
theorem isBinaryMatrix_witnessB : IsBinaryMatrix witnessB := by
  rw [isBinaryMatrix_iff]
  intro i k
  fin_cases i <;> fin_cases k <;> simp [witnessB]

/-- Every entry of `witnessA` lies in `{0, 1}`. -/
theorem isBinaryMatrix_witnessA : IsBinaryMatrix witnessA := by
  rw [isBinaryMatrix_iff]
  intro j k
  fin_cases j <;> fin_cases k <;> simp [witnessA]

/-- Every entry of `witnessX` lies in `{0, 1}`. -/
theorem isBinary_witnessX : ∀ k : Fin 4, Optimization.IsBinary (witnessX k) := by
  intro k
  fin_cases k <;> simp [witnessX]

/-- `witnessAssignment` satisfies the repaired IP feasibility predicate `IsIPFeasible`. -/
theorem isIPFeasible_witnessAssignment :
    IsIPFeasible witnessB witnessA witnessAssignment :=
  isIPFeasible_canonicalAssignment isBinaryMatrix_witnessB isBinaryMatrix_witnessA
    isBinary_witnessX (by norm_num) (by norm_num)

/-- `witnessAssignment` satisfies the literal IP feasibility predicate `IsLiteralIPFeasible`
since `threshold = 1 < 4 = K`. -/
theorem isLiteralIPFeasible_witnessAssignment :
    IsLiteralIPFeasible witnessB witnessA witnessAssignment :=
  isLiteralIPFeasible_canonicalAssignment_of_lt isBinaryMatrix_witnessB isBinaryMatrix_witnessA
    isBinary_witnessX (by norm_num) (by norm_num)

/-- `(witnessX, witnessY)` satisfies the Fortet–McCormick linearization
`\eqref{mi12}`–`\eqref{mi15}`. -/
theorem isPairwiseLinearized_witness : IsPairwiseLinearized witnessX witnessY := by
  rw [isPairwiseLinearized_iff_eq_mul isBinary_witnessX]
  intro k l _
  fin_cases k <;> fin_cases l <;> simp [witnessX, witnessY]

private def witnessFP : Fin 4 → Fin 5 → Bool
  | ⟨0, _⟩ => ![true, false, true, true, true]
  | ⟨1, _⟩ => ![true, true, false, true, true]
  | ⟨2, _⟩ => ![true, true, true, false, true]
  | ⟨3, _⟩ => ![true, false, true, true, false]

private lemma failurePatternOfMatrices_witness (k : Fin 4) :
    failurePatternOfMatrices witnessB witnessA k = witnessFP k := by
  ext idx
  cases idx using Fin.addCases with
  | left i =>
    rw [failurePatternOfMatrices_castAdd]
    fin_cases k <;> fin_cases i <;> simp [witnessB, witnessFP]
  | right j =>
    rw [failurePatternOfMatrices_natAdd]
    fin_cases k <;> fin_cases j <;> simp [witnessA, witnessFP]

private lemma fcMatrix_witness_of_eq (k l : Fin 4) (hd hf : ℕ)
    (h1 : hammingDist (witnessFP k) (witnessFP l) = hd)
    (h2 : (Finset.univ.filter fun n ↦ witnessFP k n = false).card +
      (Finset.univ.filter fun n ↦ witnessFP l n = false).card = hf) :
    fcMatrix witnessB witnessA k l = (hd : ℝ) / (hf : ℝ) := by
  rw [fcMatrix_def, failurePatternOfMatrices_witness k, failurePatternOfMatrices_witness l,
    failureCredit_def, failureCount_def, failureCount_def, h1, h2]

private lemma fcMatrix_witness_diag (k : Fin 4) : fcMatrix witnessB witnessA k k = 0 := by
  rw [fcMatrix_def, failureCredit_self]

private lemma fcMatrix_witness_01 : fcMatrix witnessB witnessA 0 1 = 1 := by
  rw [fcMatrix_witness_of_eq 0 1 2 2 (by decide) (by decide)]; norm_num

private lemma fcMatrix_witness_02 : fcMatrix witnessB witnessA 0 2 = 1 := by
  rw [fcMatrix_witness_of_eq 0 2 2 2 (by decide) (by decide)]; norm_num

private lemma fcMatrix_witness_03 : fcMatrix witnessB witnessA 0 3 = 1 / 3 := by
  rw [fcMatrix_witness_of_eq 0 3 1 3 (by decide) (by decide)]; norm_num

private lemma fcMatrix_witness_12 : fcMatrix witnessB witnessA 1 2 = 1 := by
  rw [fcMatrix_witness_of_eq 1 2 2 2 (by decide) (by decide)]; norm_num

private lemma fcMatrix_witness_13 : fcMatrix witnessB witnessA 1 3 = 1 := by
  rw [fcMatrix_witness_of_eq 1 3 3 3 (by decide) (by decide)]; norm_num

private lemma fcMatrix_witness_23 : fcMatrix witnessB witnessA 2 3 = 1 := by
  rw [fcMatrix_witness_of_eq 2 3 3 3 (by decide) (by decide)]; norm_num

private lemma individualPFC_witness_full (k : Fin 4) :
    individualPFC (fcMatrix witnessB witnessA) Finset.univ k =
      if k = 0 ∨ k = 3 then 7 / 9 else 1 := by
  rw [individualPFC_def]
  have hCard : ((Finset.univ (α := Fin 4)).card - 1 : ℕ) = 3 := by decide
  rw [hCard, Finset.sum_erase_eq_sub (f := fcMatrix witnessB witnessA k) (Finset.mem_univ k),
    Fin.sum_univ_four]
  fin_cases k <;> dsimp
  · simp [fcMatrix_witness_diag, fcMatrix_witness_01, fcMatrix_witness_02, fcMatrix_witness_03]
    norm_num
  · rw [fcMatrix_symm witnessB witnessA 1 0, fcMatrix_witness_01, fcMatrix_witness_diag,
      fcMatrix_witness_12, fcMatrix_witness_13]
    norm_num
  · rw [fcMatrix_symm witnessB witnessA 2 0, fcMatrix_symm witnessB witnessA 2 1,
      fcMatrix_witness_02, fcMatrix_witness_12, fcMatrix_witness_diag, fcMatrix_witness_23]
    norm_num
  · rw [fcMatrix_symm witnessB witnessA 3 0, fcMatrix_symm witnessB witnessA 3 1,
      fcMatrix_symm witnessB witnessA 3 2, fcMatrix_witness_03, fcMatrix_witness_13,
      fcMatrix_witness_23, fcMatrix_witness_diag]
    norm_num

/-- Minimum full-ensemble individual PFC for the witness instance equals `7 / 9`. -/
theorem pfcMinFull_witness_eq :
    pfcMinFull (fcMatrix witnessB witnessA) (by norm_num) = 7 / 9 := by
  rw [pfcMinFull_def]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans_eq
      (by simp [individualPFC_witness_full])
  · refine Finset.le_inf' _ _ fun k _ ↦ ?_
    rw [individualPFC_witness_full]
    split_ifs <;> norm_num

/-- Average full-ensemble PFC for the witness instance equals `8 / 9`. -/
theorem pfcAvgFull_witness_eq :
    pfcAvgFull (fcMatrix witnessB witnessA) = 8 / 9 := by
  rw [pfcAvgFull_def, averagePFC_def]
  have hCard : (Finset.univ (α := Fin 4)).card = 4 := by decide
  rw [hCard, Fin.sum_univ_four]
  simp [individualPFC_witness_full]
  norm_num

/-- Strict positivity `0 < PFC_{min}` on the witness instance. -/
theorem pfcMinFull_witness_pos :
    0 < pfcMinFull (fcMatrix witnessB witnessA) (by norm_num) := by
  rw [pfcMinFull_witness_eq]
  norm_num

/-- Strict separation `PFC_{min} < PFC_{avg}` (`7 / 9 < 8 / 9`) on the witness instance. -/
theorem pfcMinFull_lt_pfcAvgFull_witness :
    pfcMinFull (fcMatrix witnessB witnessA) (by norm_num) <
      pfcAvgFull (fcMatrix witnessB witnessA) := by
  rw [pfcMinFull_witness_eq, pfcAvgFull_witness_eq]
  norm_num

private lemma selectedSet_witnessX_eq :
    selectedSet witnessX = Finset.univ.filter (fun k : Fin 4 ↦ k.val < 3) := by
  ext k
  rw [mem_selectedSet_iff, Finset.mem_filter]
  fin_cases k <;> simp [witnessX]

private lemma selectedSet_witnessX_card : (selectedSet witnessX).card = 3 := by
  rw [selectedSet_witnessX_eq]
  decide

private lemma individualPFC_witness_selected {k : Fin 4} (hk : k ∈ selectedSet witnessX) :
    individualPFC (fcMatrix witnessB witnessA) (selectedSet witnessX) k = 1 := by
  rw [individualPFC_def, selectedSet_witnessX_card,
    Finset.sum_erase_eq_sub (f := fcMatrix witnessB witnessA k) hk,
    selectedSet_witnessX_eq, Finset.sum_filter, Fin.sum_univ_four]
  fin_cases k <;> dsimp
  · simp [fcMatrix_witness_diag, fcMatrix_witness_01, fcMatrix_witness_02]
  · rw [fcMatrix_symm witnessB witnessA 1 0, fcMatrix_witness_01, fcMatrix_witness_diag,
      fcMatrix_witness_12]
    simp
  · rw [fcMatrix_symm witnessB witnessA 2 0, fcMatrix_symm witnessB witnessA 2 1,
      fcMatrix_witness_02, fcMatrix_witness_12, fcMatrix_witness_diag]
    simp
  · rw [selectedSet_witnessX_eq, Finset.mem_filter] at hk
    simp at hk

/-- Joint witness feasibility for configuration **F3** (both diversity constraints `\eqref{eqpfc1}`
and `\eqref{eqpfc2}` alongside `\eqref{mi1}`–`\eqref{mi15}`). -/
theorem isF3Feasible_witness :
    IsF3Feasible witnessB witnessA (by norm_num) witnessAssignment witnessY := by
  rw [isF3Feasible_iff]
  simp only [witnessAssignment, canonicalAssignment_x]
  refine ⟨isLiteralIPFeasible_witnessAssignment, isPairwiseLinearized_witness, ?_, ?_⟩
  · have hCard : 2 ≤ (selectedSet witnessX).card := by rw [selectedSet_witnessX_card]; omega
    have hTau : 0 ≤ pfcMinFull (fcMatrix witnessB witnessA) (by norm_num) :=
      pfcMinFull_nonneg (fcMatrix_nonneg witnessB witnessA) (by norm_num)
    rw [satisfiesMinIndividualPFC_iff (fcMatrix witnessB witnessA)
      isBinary_witnessX isPairwiseLinearized_witness hTau hCard]
    intro k hk
    rw [individualPFC_witness_selected hk, pfcMinFull_witness_eq]
    norm_num
  · have hCard : 2 ≤ (selectedSet witnessX).card := by rw [selectedSet_witnessX_card]; omega
    rw [satisfiesLinearAvgPFC_iff_averagePFC_ge (fcMatrix witnessB witnessA)
      (fcMatrix_symm witnessB witnessA) _ isBinary_witnessX isPairwiseLinearized_witness hCard]
    rw [averagePFC_def, selectedSet_witnessX_card,
      Finset.sum_congr rfl fun k hk ↦ individualPFC_witness_selected hk]
    simp only [Finset.sum_const, selectedSet_witnessX_card, nsmul_eq_mul, mul_one]
    rw [pfcMinFull_witness_eq, pfcAvgFull_witness_eq]
    norm_num

/-- Joint witness feasibility for configuration **F2**. -/
theorem isF2Feasible_witness :
    IsF2Feasible witnessB witnessA (by norm_num) witnessAssignment witnessY :=
  isF2Feasible_of_isF3Feasible isF3Feasible_witness

/-- Joint witness feasibility for configuration **F1**. -/
theorem isF1Feasible_witness :
    IsF1Feasible witnessB witnessA witnessAssignment :=
  isF1Feasible_of_isF2Feasible isF2Feasible_witness

/-- Joint witness feasibility for repaired configuration **F3**. -/
theorem isF3RepairedFeasible_witness :
    IsF3RepairedFeasible witnessB witnessA (by norm_num) witnessAssignment witnessY :=
  (isF3Feasible_iff_isF3RepairedFeasible_of_lt isBinaryMatrix_witnessA (by norm_num)
    (by simp [witnessAssignment])).mp isF3Feasible_witness

/-- Joint witness feasibility for repaired configuration **F2**. -/
theorem isF2RepairedFeasible_witness :
    IsF2RepairedFeasible witnessB witnessA (by norm_num) witnessAssignment witnessY :=
  isF2RepairedFeasible_of_isF3RepairedFeasible isF3RepairedFeasible_witness

/-- `witnessAssignment` satisfies the reduced Accuracy feasibility predicate
`IsReducedAccuracyFeasible`. -/
theorem isReducedAccuracyFeasible_witnessAssignment :
    IsReducedAccuracyFeasible witnessB witnessA witnessAssignment :=
  isReducedAccuracyFeasible_of_isIPFeasible isIPFeasible_witnessAssignment

/-- `witnessAssignment` satisfies the reduced Recall feasibility predicate
`IsReducedRecallFeasible`. -/
theorem isReducedRecallFeasible_witnessAssignment :
    IsReducedRecallFeasible witnessB witnessA witnessAssignment :=
  isReducedRecallFeasible_of_isLiteralIPFeasible isLiteralIPFeasible_witnessAssignment

private lemma posVotes_witness (i : Fin 2) :
    posVotes witnessB witnessX i = if i = 0 then 3 else 2 := by
  rw [posVotes_def, Fin.sum_univ_four]
  fin_cases i <;> simp [witnessB, witnessX] <;> norm_num

private lemma negVotes_witness (j : Fin 3) :
    negVotes witnessA witnessX j = if j = 2 then 0 else 1 := by
  rw [negVotes_def, Fin.sum_univ_four]
  fin_cases j <;> simp [witnessA, witnessX]

/-- The pruned sub-ensemble `witnessAssignment` achieves `truePositives = 2` and
`trueNegatives = 3`. -/
theorem confusionCounts_witnessAssignment :
    witnessAssignment.truePositives = 2 ∧ witnessAssignment.trueNegatives = 3 := by
  rw [ConfusionAssignment.truePositives_def, ConfusionAssignment.trueNegatives_def]
  simp only [witnessAssignment, canonicalAssignment_tPos, canonicalAssignment_tNeg]
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  simp [posVotes_witness, negVotes_witness]
  norm_num

/-- Empirical confusion matrix of `witnessAssignment` equals `⟨2, 0, 0, 3⟩`. -/
theorem toConfusionMatrix_witnessAssignment :
    witnessAssignment.toConfusionMatrix = ⟨2, 0, 0, 3⟩ := by
  have hIP := isIPFeasible_witnessAssignment
  rw [isIPFeasible_def] at hIP
  have hBin : IsBinaryVariables witnessAssignment := hIP.2.2.2.2.2.2.1
  have hPos : IsPosPartition witnessAssignment := hIP.2.2.1
  have hNeg : IsNegPartition witnessAssignment := hIP.2.2.2.2.2.1
  have hTP : witnessAssignment.toConfusionMatrix.tp = 2 := by
    exact_mod_cast (ConfusionAssignment.toConfusionMatrix_tp_cast hBin).trans
      confusionCounts_witnessAssignment.1
  have hFN : witnessAssignment.toConfusionMatrix.fn = 0 := by
    have h1 : (witnessAssignment.toConfusionMatrix.fn : ℝ) = 0 := by
      rw [ConfusionAssignment.toConfusionMatrix_fn_cast hBin]
      have hAdd := ConfusionAssignment.truePositives_add_falseNegatives hPos
      have hTP' := confusionCounts_witnessAssignment.1
      norm_num at hAdd
      linarith
    exact_mod_cast h1
  have hTN : witnessAssignment.toConfusionMatrix.tn = 3 := by
    exact_mod_cast (ConfusionAssignment.toConfusionMatrix_tn_cast hBin).trans
      confusionCounts_witnessAssignment.2
  have hFP : witnessAssignment.toConfusionMatrix.fp = 0 := by
    have h1 : (witnessAssignment.toConfusionMatrix.fp : ℝ) = 0 := by
      rw [ConfusionAssignment.toConfusionMatrix_fp_cast hBin]
      have hAdd := ConfusionAssignment.trueNegatives_add_falsePositives hNeg
      have hTN' := confusionCounts_witnessAssignment.2
      norm_num at hAdd
      linarith
    exact_mod_cast h1
  exact ProbabilityTheory.ConfusionMatrix.ext hTP hFN hFP hTN

/-- Overall classification accuracy of `witnessAssignment` equals `1`. -/
theorem accuracy_witnessAssignment : witnessAssignment.accuracy = 1 := by
  rw [ConfusionAssignment.accuracy_def, confusionCounts_witnessAssignment.1,
    confusionCounts_witnessAssignment.2]
  norm_num

/-- Positive-class recall of `witnessAssignment` equals `1`. -/
theorem recallScore_witnessAssignment : witnessAssignment.recallScore = 1 := by
  have hIP := isIPFeasible_witnessAssignment
  rw [isIPFeasible_def] at hIP
  rw [ConfusionAssignment.recallScore_eq_truePositives_div hIP.2.2.1,
    confusionCounts_witnessAssignment.1]
  norm_num

/-- Balanced accuracy of `witnessAssignment` equals `1` (100% on both classes). -/
theorem balancedAccuracy_witnessAssignment : witnessAssignment.balancedAccuracy = 1 := by
  have hIP := isIPFeasible_witnessAssignment
  rw [isIPFeasible_def] at hIP
  have hPart : IsPosPartition witnessAssignment ∧ IsNegPartition witnessAssignment :=
    ⟨hIP.2.2.1, hIP.2.2.2.2.2.1⟩
  rw [ConfusionAssignment.balancedAccuracy_eq_div hPart.1 hPart.2,
    confusionCounts_witnessAssignment.1, confusionCounts_witnessAssignment.2]
  norm_num

/-- Under the imbalanced $\theta$-weights (`θ = 2 / 5`), `witnessAssignment` achieves objective
value `12 / 5`. -/
theorem evalWeights_thetaWeights_witnessAssignment :
    witnessAssignment.evalWeights (thetaWeights 2 3) = 12 / 5 := by
  have hIP := isIPFeasible_witnessAssignment
  rw [isIPFeasible_def] at hIP
  have hPart : IsPosPartition witnessAssignment ∧ IsNegPartition witnessAssignment :=
    ⟨hIP.2.2.1, hIP.2.2.2.2.2.1⟩
  rw [evalWeights_thetaWeights_eq (by norm_num) (by norm_num) hPart.1 hPart.2,
    balancedAccuracy_witnessAssignment]
  norm_num

/-- `witnessAssignment` globally maximizes `balancedAccuracy` over
`{s | IsIPFeasible witnessB witnessA s}`. -/
theorem isMaxOn_balancedAccuracy_witnessAssignment :
    IsMaxOn ConfusionAssignment.balancedAccuracy
      {s | IsIPFeasible witnessB witnessA s} witnessAssignment := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  intro s hs
  rw [isIPFeasible_def] at hs
  have hTP : s.truePositives ≤ 2 := by
    exact_mod_cast ConfusionAssignment.truePositives_le hs.2.2.1 hs.2.2.2.2.2.2.1
  have hTN : s.trueNegatives ≤ 3 := by
    exact_mod_cast ConfusionAssignment.trueNegatives_le hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
  rw [ConfusionAssignment.balancedAccuracy_eq_div hs.2.2.1 hs.2.2.2.2.2.1,
    balancedAccuracy_witnessAssignment]
  linarith

/-- `witnessAssignment` globally maximizes the $\theta$-weighted objective over
`{s | IsIPFeasible witnessB witnessA s}` (instantiating Theorem 1). -/
theorem isMaxOn_thetaWeights_witnessAssignment :
    IsMaxOn (fun s ↦ s.evalWeights (thetaWeights 2 3))
      {s | IsIPFeasible witnessB witnessA s} witnessAssignment :=
  (isMaxOn_thetaWeights_iff_balancedAccuracy_of_isIPFeasible (by norm_num) (by norm_num)
    isIPFeasible_witnessAssignment).mpr isMaxOn_balancedAccuracy_witnessAssignment

/-- `witnessAssignment` globally maximizes the Accuracy-weighted objective over
`{s | IsIPFeasible witnessB witnessA s}`. -/
theorem isMaxOn_accuracyWeights_witnessAssignment :
    IsMaxOn (fun s ↦ s.evalWeights accuracyWeights)
      {s | IsIPFeasible witnessB witnessA s} witnessAssignment := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  intro s hs
  rw [isIPFeasible_def] at hs
  have hTP : s.truePositives ≤ 2 := by
    exact_mod_cast ConfusionAssignment.truePositives_le hs.2.2.1 hs.2.2.2.2.2.2.1
  have hTN : s.trueNegatives ≤ 3 := by
    exact_mod_cast ConfusionAssignment.trueNegatives_le hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
  rw [ConfusionAssignment.evalWeights_accuracyWeights,
    ConfusionAssignment.evalWeights_accuracyWeights,
    confusionCounts_witnessAssignment.1, confusionCounts_witnessAssignment.2]
  linarith

/-- `(witnessAssignment, witnessY)` globally maximizes the Accuracy-weighted objective over the
**F3**-feasible region `{p | IsF3Feasible witnessB witnessA (by norm_num) p.1 p.2}`. -/
theorem isMaxOn_accuracyWeights_F3_witness :
    IsMaxOn
      (fun p : ConfusionAssignment 2 3 4 × (Fin 4 → Fin 4 → ℝ) ↦
        p.1.evalWeights accuracyWeights)
      {p | IsF3Feasible witnessB witnessA (by norm_num) p.1 p.2}
      (witnessAssignment, witnessY) := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  rintro ⟨s, y⟩ hp
  rw [isF3Feasible_iff] at hp
  exact isMaxOn_accuracyWeights_witnessAssignment (isIPFeasible_of_isLiteralIPFeasible hp.1)

/-- `witnessAssignment` globally maximizes the Recall-weighted objective over
`{s | IsLiteralIPFeasible witnessB witnessA s}`. -/
theorem isMaxOn_recallWeights_witnessAssignment :
    IsMaxOn (fun s ↦ s.evalWeights recallWeights)
      {s | IsLiteralIPFeasible witnessB witnessA s} witnessAssignment := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  intro s hs
  have hsIP := isIPFeasible_of_isLiteralIPFeasible hs
  rw [isIPFeasible_def] at hsIP
  have hTP := ConfusionAssignment.truePositives_le hsIP.2.2.1 hsIP.2.2.2.2.2.2.1
  rw [ConfusionAssignment.evalWeights_recallWeights,
    ConfusionAssignment.evalWeights_recallWeights, confusionCounts_witnessAssignment.1]
  exact hTP

end JointWitness

/-! ### Boundary counterexample for `\eqref{mi5}` at `L = K` -/

section LiteralMi5Counterexample

/-- Positive-class matrix (`1 × 2`) for the `\eqref{mi5}` boundary counterexample. -/
def counterB : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Negative-class matrix (`1 × 2`) where neither classifier makes a false-positive error. -/
def counterA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 0

/-- Every entry of `counterB` lies in `{0, 1}`. -/
theorem isBinaryMatrix_counterB : IsBinaryMatrix counterB := by
  rw [isBinaryMatrix_iff]
  intro i k
  fin_cases i
  fin_cases k <;> simp [counterB]

/-- Every entry of `counterA` lies in `{0, 1}`. -/
theorem isBinaryMatrix_counterA : IsBinaryMatrix counterA := by
  rw [isBinaryMatrix_iff]
  intro j k
  fin_cases j
  fin_cases k <;> simp [counterA]

/-- Counterexample to literal `\eqref{mi5}` at `L = K`: for `(counterB, counterA)` (`K = 2`,
`N₁ = 1`, `N₀ = 1`), no `ConfusionAssignment` with `threshold = 2 = K` satisfies
`IsLiteralIPFeasible counterB counterA s`, because `\eqref{mi5}` demands `3 ≤ 2 * tNeg 0`. -/
theorem not_isLiteralIPFeasible_at_threshold_eq_K
    (s : ConfusionAssignment 1 1 2) (hThresh : s.threshold = 2) :
    ¬ IsLiteralIPFeasible counterB counterA s := by
  intro hs
  rw [isLiteralIPFeasible_iff isBinaryMatrix_counterA] at hs
  have hVote := hs.2 (by exact_mod_cast hThresh) 0
  rw [negVotes_def, Fin.sum_univ_two] at hVote
  simp [counterA] at hVote
  linarith

/-- Under the repaired Big-$M = K + 1$ constraint `IsNegLowerBigM` (`IsIPFeasible`), selecting
both classifiers (`x = 1`) at threshold `L = 2 = K` admits a unique feasible assignment. -/
theorem existsUnique_isIPFeasible_at_threshold_eq_K :
    ∃! s : ConfusionAssignment 1 1 2,
      s.x = (fun _ ↦ 1) ∧ s.threshold = 2 ∧ IsIPFeasible counterB counterA s :=
  existsUnique_confusionAssignment_of_isIPFeasible isBinaryMatrix_counterB isBinaryMatrix_counterA
    (fun _ ↦ Optimization.isBinary_one) (by norm_num) (by norm_num)

/-- Even when `L = S = K` (`x = 1`, `selectedCount x = 2`, `threshold = 2`), the canonical
assignment on `(counterB, counterA)` fails `IsLiteralIPFeasible`. -/
theorem not_isLiteralIPFeasible_canonicalAssignment_at_threshold_eq_K :
    ¬ IsLiteralIPFeasible counterB counterA
      (canonicalAssignment counterB counterA (fun _ ↦ 1) 2) :=
  not_isLiteralIPFeasible_at_threshold_eq_K _ (canonicalAssignment_threshold _ _ _ _)

/-- At `L = S = K` (`x = 1`, `selectedCount s.x = 2`, `s.threshold = 2`), there is a unique
repaired-feasible assignment `s : ConfusionAssignment 1 1 2`, and it violates
`IsLiteralIPFeasible`. -/
theorem existsUnique_isIPFeasible_at_threshold_eq_K_and_selectedCount_eq_K :
    ∃! s : ConfusionAssignment 1 1 2,
      s.x = (fun _ ↦ 1) ∧ selectedCount s.x = 2 ∧ s.threshold = 2 ∧
        0 ≤ s.threshold ∧ (s.threshold : ℝ) ≤ selectedCount s.x ∧
        IsIPFeasible counterB counterA s ∧ ¬ IsLiteralIPFeasible counterB counterA s := by
  obtain ⟨s₀, ⟨hx₀, hL₀, hIP₀⟩, hUniq⟩ := existsUnique_isIPFeasible_at_threshold_eq_K
  have hS₀ : selectedCount s₀.x = 2 := by
    rw [hx₀, selectedCount_def, Fin.sum_univ_two]
    norm_num
  have hL0 : 0 ≤ s₀.threshold := by omega
  have hLS : (s₀.threshold : ℝ) ≤ selectedCount s₀.x := by
    rw [hS₀, hL₀]
    norm_num
  refine ⟨s₀, ⟨hx₀, hS₀, hL₀, hL0, hLS, hIP₀,
    not_isLiteralIPFeasible_at_threshold_eq_K s₀ hL₀⟩, ?_⟩
  rintro s ⟨hx, _, hL, _, _, hIP, _⟩
  exact hUniq s ⟨hx, hL, hIP⟩

end LiteralMi5Counterexample

/-! ### Counterexample to the `PFC_k = 1` prose remark (`main.tex`, line 203) -/

section PFCEqOneCounterexample

/-- Positive-class matrix (`2 × 3`) for the `PFC_k = 1` counterexample (`main.tex`, line 203). -/
def pfcCounterB : Matrix (Fin 2) (Fin 3) ℝ := ![![0, 1, 1], ![1, 0, 1]]

/-- Negative-class matrix (`1 × 3`) for the `PFC_k = 1` counterexample (`main.tex`, line 203). -/
def pfcCounterA : Matrix (Fin 1) (Fin 3) ℝ := ![![0, 0, 1]]

/-- Every entry of `pfcCounterB` lies in `{0, 1}`. -/
theorem isBinaryMatrix_pfcCounterB : IsBinaryMatrix pfcCounterB := by
  rw [isBinaryMatrix_iff]
  intro i k
  fin_cases i <;> fin_cases k <;> simp [pfcCounterB]

/-- Every entry of `pfcCounterA` lies in `{0, 1}`. -/
theorem isBinaryMatrix_pfcCounterA : IsBinaryMatrix pfcCounterA := by
  rw [isBinaryMatrix_iff]
  intro j k
  fin_cases j
  fin_cases k <;> simp [pfcCounterA]

private def pfcCounterFP : Fin 3 → Fin 3 → Bool
  | ⟨0, _⟩ => ![false, true, true]
  | ⟨1, _⟩ => ![true, false, true]
  | ⟨2, _⟩ => ![true, true, false]

private lemma failurePatternOfMatrices_pfcCounter (k : Fin 3) :
    failurePatternOfMatrices pfcCounterB pfcCounterA k = pfcCounterFP k := by
  ext idx
  cases idx using Fin.addCases with
  | left i =>
    rw [failurePatternOfMatrices_castAdd]
    fin_cases k <;> fin_cases i <;> simp [pfcCounterB, pfcCounterFP]
  | right j =>
    rw [failurePatternOfMatrices_natAdd]
    fin_cases k <;> fin_cases j <;> simp [pfcCounterA, pfcCounterFP]

private lemma failureCount_pfcCounterFP (k : Fin 3) :
    failureCount (pfcCounterFP k) = 1 := by
  rw [failureCount_def]
  fin_cases k <;> decide

private lemma fcMatrix_pfcCounter_zero_ne {l : Fin 3} (hl : l ≠ 0) :
    fcMatrix pfcCounterB pfcCounterA 0 l = 1 := by
  rw [fcMatrix_def, failurePatternOfMatrices_pfcCounter 0,
    failurePatternOfMatrices_pfcCounter l, failureCredit_def,
    failureCount_pfcCounterFP 0, failureCount_pfcCounterFP l]
  fin_cases l <;> dsimp
  · exact absurd rfl hl
  · have hd : hammingDist (pfcCounterFP 0) (pfcCounterFP 1) = 2 := by decide
    rw [hd]
    norm_num
  · have hd : hammingDist (pfcCounterFP 0) (pfcCounterFP 2) = 2 := by decide
    rw [hd]
    norm_num

private def pfcCounterPred : Fin 3 → Fin 3 → Bool
  | ⟨0, _⟩ => ![false, true, false]
  | ⟨1, _⟩ => ![true, false, false]
  | ⟨2, _⟩ => ![true, true, true]

private lemma classifierPredict_pfcCounter (k : Fin 3) :
    classifierPredict pfcCounterB pfcCounterA k = pfcCounterPred k := by
  ext idx
  cases idx using Fin.addCases with
  | left i =>
    rw [classifierPredict_castAdd]
    fin_cases k <;> fin_cases i <;> simp [pfcCounterB, pfcCounterPred]
  | right j =>
    rw [classifierPredict_natAdd]
    fin_cases k <;> fin_cases j <;> simp [pfcCounterA, pfcCounterPred]

/-- Classifier `0` attains `PFC_0 = 1` on `(pfcCounterB, pfcCounterA)`. -/
theorem individualPFC_pfcCounter_zero :
    individualPFC (fcMatrix pfcCounterB pfcCounterA) Finset.univ 0 = 1 := by
  have hLe : ∀ a b, fcMatrix pfcCounterB pfcCounterA a b ≤ 1 := fun a b ↦ by
    rw [fcMatrix_def]
    exact failureCredit_le_one _ _
  rw [individualPFC_eq_one_iff hLe (Finset.mem_univ (0 : Fin 3)) (by decide)]
  intro l hl
  exact fcMatrix_pfcCounter_zero_ne (Finset.mem_erase.mp hl).1

/-- Counterexample refuting the prose remark (`main.tex`, line 203) that `PFC_k = 1` implies
classifier `k` classifies all data points differently from every other classifier and that all
other classifiers are identical among themselves. -/
theorem exists_individualPFC_eq_one_counterexample :
    IsLiteralIPFeasible pfcCounterB pfcCounterA
        (canonicalAssignment pfcCounterB pfcCounterA (fun _ ↦ 1) 1) ∧
      (∀ k : Fin 3,
        0 < failureCount (failurePatternOfMatrices pfcCounterB pfcCounterA k)) ∧
      individualPFC (fcMatrix pfcCounterB pfcCounterA) Finset.univ 0 = 1 ∧
      (∃ k : Fin 3, k ≠ 0 ∧ ∃ p : Fin (2 + 1),
        classifierPredict pfcCounterB pfcCounterA 0 p =
          classifierPredict pfcCounterB pfcCounterA k p ∧
        failurePatternOfMatrices pfcCounterB pfcCounterA 0 p =
          failurePatternOfMatrices pfcCounterB pfcCounterA k p) ∧
      (∃ k₁ k₂ : Fin 3, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧
        failurePatternOfMatrices pfcCounterB pfcCounterA k₁ ≠
          failurePatternOfMatrices pfcCounterB pfcCounterA k₂ ∧
        classifierPredict pfcCounterB pfcCounterA k₁ ≠
          classifierPredict pfcCounterB pfcCounterA k₂) := by
  refine ⟨isLiteralIPFeasible_canonicalAssignment_of_lt isBinaryMatrix_pfcCounterB
    isBinaryMatrix_pfcCounterA (fun _ ↦ Optimization.isBinary_one) (by norm_num) (by norm_num),
    fun k ↦ ?_, individualPFC_pfcCounter_zero, ?_, ?_⟩
  · rw [failurePatternOfMatrices_pfcCounter k, failureCount_pfcCounterFP k]
    exact Nat.one_pos
  · refine ⟨1, by decide, 2, ?_, ?_⟩
    · rw [classifierPredict_pfcCounter 0, classifierPredict_pfcCounter 1]
      decide
    · rw [failurePatternOfMatrices_pfcCounter 0, failurePatternOfMatrices_pfcCounter 1]
      decide
  · refine ⟨1, 2, by decide, by decide, by decide, ?_, ?_⟩
    · rw [failurePatternOfMatrices_pfcCounter 1, failurePatternOfMatrices_pfcCounter 2]
      decide
    · rw [classifierPredict_pfcCounter 1, classifierPredict_pfcCounter 2]
      decide

end PFCEqOneCounterexample

end Papers.arxiv_2205_01088
