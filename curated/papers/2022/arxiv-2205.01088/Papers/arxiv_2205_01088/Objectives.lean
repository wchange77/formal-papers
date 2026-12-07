module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcelo Antônio Mendes Bastos, Humberto Brandão César de Oliveira, and Cristiano Arbex Valle,
"Ensemble pruning via an integer programming approach with diversity constraints",
arXiv:2205.01088 (v1), https://arxiv.org/abs/2205.01088. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Statistics.Classification.ConfusionMatrix.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2205_01088.Formulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Objective Function Configurations and Balanced Accuracy Equivalence

This module formalizes Section 3.1 and Section 5.3 of
Marcelo Antônio Mendes Bastos, Humberto Brandão César de Oliveira, and Cristiano Arbex Valle,
*"Ensemble pruning via an integer programming approach with diversity constraints"*
(`arXiv:2205.01088v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Objective weight configurations**:
  - `accuracyWeights`, `recallWeights`, `imbalanceLevel`, `thetaWeights`: weight configurations
    for Accuracy (`W_T^+ = W_T^- = 1`, `W_F^+ = W_F^- = 0`), Recall (`W_T^+ = 1`,
    `W_T^- = W_F^+ = W_F^- = 0`), and imbalanced datasets (`θ = N₁ / (N₀ + N₁)`,
    `W_T^+ = 1 - θ`, `W_T^- = θ`, `W_F^+ = W_F^- = 0`).
  - `ConfusionAssignment.evalWeights_eq_counts`: evaluation of `ConfusionAssignment.evalWeights`
    in terms of the four confusion-matrix counts.
- **Classification metrics and `ProbabilityTheory.ConfusionMatrix` bridges**:
  - `ConfusionAssignment.accuracy`, `ConfusionAssignment.recallScore`,
    `ConfusionAssignment.balancedAccuracy`: standard classification accuracy, recall, and
    balanced accuracy (`\eqref{eq:ba}`).
  - `ConfusionAssignment.toConfusionMatrix_accuracy`,
    `ConfusionAssignment.toConfusionMatrix_truePositiveRate`,
    `ConfusionAssignment.toConfusionMatrix_balancedAccuracy`: agreement with the canonical
    `ProbabilityTheory.ConfusionMatrix` metrics.
- **Constraint redundancy**:
  - `IsReducedAccuracyFeasible`, `IsReducedRecallFeasible`, `IsReducedRecallRepairedFeasible`,
    optimality-preservation theorems, and exact maximizer-equivalence theorems
    (`isMaxOn_accuracyWeights_reduced_iff`, `isMaxOn_recallWeights_reduced_iff`,
    `isMaxOn_recallWeights_reducedRepaired_iff`) showing that `\eqref{mi2}` and `\eqref{mi5}`
    are redundant under Accuracy maximization and `\eqref{mi2}` is redundant under Recall
    maximization.
- **Balanced accuracy equivalence (`Theorem 1`, )**:
  - `evalWeights_thetaWeights_eq`: exact scaling identity `z = (2 * N₀ * N₁ / (N₀ + N₁)) * BA`.
  - `evalWeights_thetaWeights_le_iff_balancedAccuracy_le`,
    `isMaxOn_thetaWeights_iff_isMaxOn_balancedAccuracy`,
    `isMaxOn_thetaWeights_iff_balancedAccuracy_of_isIPFeasible`,
    `isMaxOn_thetaWeights_iff_balancedAccuracy_of_isLiteralIPFeasible`, and
    `isMaxOn_thetaWeights_iff_toConfusionMatrix_balancedAccuracy_of_isIPFeasible`: order and
    global-maximizer equivalence between the $\theta$-weighted objective and balanced accuracy.

## Source correspondence

- Section 3.1: weight configurations, metric reductions, and redundancy of
  `\eqref{mi2}` and `\eqref{mi5}` under maximization.
- Section 5.3 ( and ): Balanced Accuracy definition and
  equivalence with maximizing the $\theta$-weighted objective configuration.

## Formalization notes

- As noted in `Papers/arxiv_2205_01088/README.md` (`## Formalization Notes`), equation
  `\eqref{mi5}` in `main.tex` (line 161) uses Big-$M$ constant $K$ instead of $K + 1$.
  Accordingly, dropping `\eqref{mi2}` and `\eqref{mi5}` under Accuracy maximization preserves
  exact optimal solutions on `IsIPFeasible` for all `0 ≤ threshold ≤ K` and on
  `IsLiteralIPFeasible` when `threshold < K`, while dropping `\eqref{mi2}` under Recall
  maximization preserves exact optimal solutions on both `IsLiteralIPFeasible` and
  `IsIPFeasible` for all `0 ≤ threshold ≤ K`.
-/

public section

namespace Papers.arxiv_2205_01088

open Optimization ProbabilityTheory

/-! ### Confusion-matrix weight configurations and classification metrics -/

section WeightsAndMetrics

/-- Expresses `evalWeights` in terms of the four confusion-matrix pattern totals. -/
theorem ConfusionAssignment.evalWeights_eq_counts {N₁ N₀ K : ℕ}
    (s : ConfusionAssignment N₁ N₀ K) (w : ConfusionWeights) :
    s.evalWeights w =
      w.wTPos * s.truePositives + w.wFNeg * s.falseNegatives +
        w.wTNeg * s.trueNegatives + w.wFPos * s.falsePositives := by
  rw [s.evalWeights_def, s.weightedObj_eq_counts]

/-- Accuracy weight configuration `W_T^+ = W_T^- = 1`, `W_F^+ = W_F^- = 0`. -/
def accuracyWeights : ConfusionWeights where
  wTPos := 1
  wFNeg := 0
  wTNeg := 1
  wFPos := 0

@[simp] lemma accuracyWeights_wTPos : accuracyWeights.wTPos = 1 := by rw [accuracyWeights]
@[simp] lemma accuracyWeights_wFNeg : accuracyWeights.wFNeg = 0 := by rw [accuracyWeights]
@[simp] lemma accuracyWeights_wTNeg : accuracyWeights.wTNeg = 1 := by rw [accuracyWeights]
@[simp] lemma accuracyWeights_wFPos : accuracyWeights.wFPos = 0 := by rw [accuracyWeights]

/-- Recall weight configuration `W_T^+ = 1`, `W_T^- = W_F^+ = W_F^- = 0`. -/
def recallWeights : ConfusionWeights where
  wTPos := 1
  wFNeg := 0
  wTNeg := 0
  wFPos := 0

@[simp] lemma recallWeights_wTPos : recallWeights.wTPos = 1 := by rw [recallWeights]
@[simp] lemma recallWeights_wFNeg : recallWeights.wFNeg = 0 := by rw [recallWeights]
@[simp] lemma recallWeights_wTNeg : recallWeights.wTNeg = 0 := by rw [recallWeights]
@[simp] lemma recallWeights_wFPos : recallWeights.wFPos = 0 := by rw [recallWeights]

/-- Dataset imbalance ratio `θ = N₁ / (N₀ + N₁)` representing the positive class fraction. -/
noncomputable def imbalanceLevel (N₁ N₀ : ℕ) : ℝ :=
  (N₁ : ℝ) / ((N₀ + N₁ : ℕ) : ℝ)

lemma imbalanceLevel_def (N₁ N₀ : ℕ) :
    imbalanceLevel N₁ N₀ = (N₁ : ℝ) / ((N₀ + N₁ : ℕ) : ℝ) := by
  rw [imbalanceLevel]

/-- Nonnegativity of `imbalanceLevel`. -/
theorem imbalanceLevel_nonneg (N₁ N₀ : ℕ) : 0 ≤ imbalanceLevel N₁ N₀ := by
  rw [imbalanceLevel_def]
  positivity

/-- Upper bound `imbalanceLevel N₁ N₀ ≤ 1`. -/
theorem imbalanceLevel_le_one (N₁ N₀ : ℕ) : imbalanceLevel N₁ N₀ ≤ 1 := by
  rw [imbalanceLevel_def]
  by_cases h : N₀ + N₁ = 0
  · simp [h]
  · have hpos : (0 : ℝ) < ((N₀ + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast Nat.le_add_left N₁ N₀

/-- Complement identity `1 - imbalanceLevel N₁ N₀ = N₀ / (N₀ + N₁)` when `0 < N₀ + N₁`. -/
theorem one_sub_imbalanceLevel {N₁ N₀ : ℕ} (hN : 0 < N₀ + N₁) :
    1 - imbalanceLevel N₁ N₀ = (N₀ : ℝ) / ((N₀ + N₁ : ℕ) : ℝ) := by
  rw [imbalanceLevel_def]
  have hpos : ((N₀ + N₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  rw [one_sub_div hpos]
  congr 1
  push_cast
  ring

/-- Imbalanced $\theta$-weighted configuration `W_T^+ = 1 - θ`, `W_T^- = θ`, `W_F^+ = W_F^- = 0`. -/
noncomputable def thetaWeights (N₁ N₀ : ℕ) : ConfusionWeights where
  wTPos := 1 - imbalanceLevel N₁ N₀
  wFNeg := 0
  wTNeg := imbalanceLevel N₁ N₀
  wFPos := 0

@[simp] lemma thetaWeights_wTPos (N₁ N₀ : ℕ) :
    (thetaWeights N₁ N₀).wTPos = 1 - imbalanceLevel N₁ N₀ := by rw [thetaWeights]
@[simp] lemma thetaWeights_wFNeg (N₁ N₀ : ℕ) :
    (thetaWeights N₁ N₀).wFNeg = 0 := by rw [thetaWeights]
@[simp] lemma thetaWeights_wTNeg (N₁ N₀ : ℕ) :
    (thetaWeights N₁ N₀).wTNeg = imbalanceLevel N₁ N₀ := by rw [thetaWeights]
@[simp] lemma thetaWeights_wFPos (N₁ N₀ : ℕ) :
    (thetaWeights N₁ N₀).wFPos = 0 := by rw [thetaWeights]

namespace ConfusionAssignment

variable {N₁ N₀ K : ℕ}

/-- Overall classification accuracy `(T⁺ + T⁻) / (N₀ + N₁)`. -/
noncomputable def accuracy (s : ConfusionAssignment N₁ N₀ K) : ℝ :=
  (s.truePositives + s.trueNegatives) / ((N₀ + N₁ : ℕ) : ℝ)

lemma accuracy_def (s : ConfusionAssignment N₁ N₀ K) :
    s.accuracy = (s.truePositives + s.trueNegatives) / ((N₀ + N₁ : ℕ) : ℝ) := by
  rw [accuracy]

/-- Positive-class recall `T⁺ / (T⁺ + F⁻)`. -/
noncomputable def recallScore (s : ConfusionAssignment N₁ N₀ K) : ℝ :=
  s.truePositives / (s.truePositives + s.falseNegatives)

lemma recallScore_def (s : ConfusionAssignment N₁ N₀ K) :
    s.recallScore = s.truePositives / (s.truePositives + s.falseNegatives) := by
  rw [recallScore]

/-- Balanced accuracy `\eqref{eq:ba}`:
`((T⁺ / (T⁺ + F⁻)) + (T⁻ / (T⁻ + F⁺))) / 2`. -/
noncomputable def balancedAccuracy (s : ConfusionAssignment N₁ N₀ K) : ℝ :=
  (s.truePositives / (s.truePositives + s.falseNegatives) +
    s.trueNegatives / (s.trueNegatives + s.falsePositives)) / 2

lemma balancedAccuracy_def (s : ConfusionAssignment N₁ N₀ K) :
    s.balancedAccuracy =
      (s.truePositives / (s.truePositives + s.falseNegatives) +
        s.trueNegatives / (s.trueNegatives + s.falsePositives)) / 2 := by
  rw [balancedAccuracy]

/-- Under `\eqref{mi3}`, `recallScore` simplifies to `T⁺ / N₁`. -/
theorem recallScore_eq_truePositives_div {s : ConfusionAssignment N₁ N₀ K}
    (hPos : IsPosPartition s) :
    s.recallScore = s.truePositives / (N₁ : ℝ) := by
  rw [recallScore_def, truePositives_add_falseNegatives hPos]

/-- Under `\eqref{mi3}` and `\eqref{mi6}`, `balancedAccuracy` simplifies to
`((T⁺ / N₁) + (T⁻ / N₀)) / 2`. -/
theorem balancedAccuracy_eq_div {s : ConfusionAssignment N₁ N₀ K}
    (hPos : IsPosPartition s) (hNeg : IsNegPartition s) :
    s.balancedAccuracy = (s.truePositives / (N₁ : ℝ) + s.trueNegatives / (N₀ : ℝ)) / 2 := by
  rw [balancedAccuracy_def, truePositives_add_falseNegatives hPos,
    trueNegatives_add_falsePositives hNeg]

/-- Under `accuracyWeights`, the objective evaluates to `T⁺ + T⁻`. -/
@[simp]
theorem evalWeights_accuracyWeights (s : ConfusionAssignment N₁ N₀ K) :
    s.evalWeights accuracyWeights = s.truePositives + s.trueNegatives := by
  rw [evalWeights_eq_counts]
  simp

/-- Under `accuracyWeights`, the objective equals `(N₀ + N₁) * accuracy` whenever `0 < N₀ + N₁`. -/
theorem evalWeights_accuracyWeights_eq_mul_accuracy (s : ConfusionAssignment N₁ N₀ K)
    (hN : 0 < N₀ + N₁) :
    s.evalWeights accuracyWeights = ((N₀ + N₁ : ℕ) : ℝ) * s.accuracy := by
  rw [evalWeights_accuracyWeights, accuracy_def]
  have hne : ((N₀ + N₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  field_simp [hne]

/-- Maximizing `evalWeights accuracyWeights` is order-equivalent to maximizing `accuracy`. -/
theorem accuracy_le_iff_evalWeights_accuracyWeights_le
    {s₁ s₂ : ConfusionAssignment N₁ N₀ K} (hN : 0 < N₀ + N₁) :
    s₁.accuracy ≤ s₂.accuracy ↔
      s₁.evalWeights accuracyWeights ≤ s₂.evalWeights accuracyWeights := by
  rw [evalWeights_accuracyWeights_eq_mul_accuracy s₁ hN,
    evalWeights_accuracyWeights_eq_mul_accuracy s₂ hN]
  have hpos : (0 : ℝ) < ((N₀ + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  exact (mul_le_mul_iff_right₀ hpos).symm

/-- Under `recallWeights`, the objective evaluates to `T⁺`. -/
@[simp]
theorem evalWeights_recallWeights (s : ConfusionAssignment N₁ N₀ K) :
    s.evalWeights recallWeights = s.truePositives := by
  rw [evalWeights_eq_counts]
  simp

/-- Under `recallWeights` and `\eqref{mi3}`, the objective equals `N₁ * recallScore` for
`0 < N₁`. -/
theorem evalWeights_recallWeights_eq_mul_recallScore {s : ConfusionAssignment N₁ N₀ K}
    (hN₁ : 0 < N₁) (hPos : IsPosPartition s) :
    s.evalWeights recallWeights = (N₁ : ℝ) * s.recallScore := by
  rw [evalWeights_recallWeights, recallScore_eq_truePositives_div hPos]
  have hne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN₁)
  field_simp [hne]

/-- Maximizing `evalWeights recallWeights` is order-equivalent to maximizing `recallScore`. -/
theorem recallScore_le_iff_evalWeights_recallWeights_le
    {s₁ s₂ : ConfusionAssignment N₁ N₀ K} (hN₁ : 0 < N₁)
    (hPos₁ : IsPosPartition s₁) (hPos₂ : IsPosPartition s₂) :
    s₁.recallScore ≤ s₂.recallScore ↔
      s₁.evalWeights recallWeights ≤ s₂.evalWeights recallWeights := by
  rw [evalWeights_recallWeights_eq_mul_recallScore hN₁ hPos₁,
    evalWeights_recallWeights_eq_mul_recallScore hN₁ hPos₂]
  have hpos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  exact (mul_le_mul_iff_right₀ hpos).symm

/-- Under binary variables and both partition constraints, the canonical
`ConfusionMatrix.accuracy` of `s.toConfusionMatrix` agrees with `s.accuracy`. -/
theorem toConfusionMatrix_accuracy {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) (hPos : IsPosPartition s) (hNeg : IsNegPartition s) :
    s.toConfusionMatrix.accuracy = s.accuracy := by
  rw [ConfusionMatrix.accuracy_def, accuracy_def,
    toConfusionMatrix_tp_cast hBin, toConfusionMatrix_tn_cast hBin,
    toConfusionMatrix_total hBin hPos hNeg, Nat.add_comm N₁ N₀]

/-- Under binary variables, the canonical `ConfusionMatrix.truePositiveRate` of
`s.toConfusionMatrix` agrees with `s.recallScore`. -/
theorem toConfusionMatrix_truePositiveRate {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) :
    s.toConfusionMatrix.truePositiveRate = s.recallScore := by
  rw [ConfusionMatrix.truePositiveRate_def, ConfusionMatrix.posTotal_def, Nat.cast_add,
    toConfusionMatrix_tp_cast hBin, toConfusionMatrix_fn_cast hBin, recallScore_def]

/-- Under binary variables, the canonical `ConfusionMatrix.balancedAccuracy` of
`s.toConfusionMatrix` agrees with `s.balancedAccuracy`. -/
theorem toConfusionMatrix_balancedAccuracy {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) :
    s.toConfusionMatrix.balancedAccuracy = s.balancedAccuracy := by
  rw [ConfusionMatrix.balancedAccuracy_def, ConfusionMatrix.truePositiveRate_def,
    ConfusionMatrix.trueNegativeRate_def, ConfusionMatrix.posTotal_def,
    ConfusionMatrix.negTotal_def, Nat.cast_add, Nat.cast_add,
    toConfusionMatrix_tp_cast hBin, toConfusionMatrix_fn_cast hBin,
    toConfusionMatrix_fp_cast hBin, toConfusionMatrix_tn_cast hBin,
    add_comm s.falsePositives s.trueNegatives, balancedAccuracy_def]

end ConfusionAssignment

end WeightsAndMetrics

/-! ### Constraint redundancy under Accuracy and Recall maximization -/

section ConstraintRedundancy

variable {N₁ N₀ K : ℕ}

/-- Reduced feasibility predicate for Accuracy maximization omitting the upper-bound constraints
`\eqref{mi2}` (`IsPosLowerBigM`) and `\eqref{mi5}` (`IsNegLowerBigM`). -/
def IsReducedAccuracyFeasible (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  IsPosUpperBigM B s ∧ IsPosPartition s ∧
    IsNegUpperBigM A s ∧ IsNegPartition s ∧
    IsBinaryVariables s ∧ IsThresholdInRange s

lemma isReducedAccuracyFeasible_def
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsReducedAccuracyFeasible B A s =
      (IsPosUpperBigM B s ∧ IsPosPartition s ∧
        IsNegUpperBigM A s ∧ IsNegPartition s ∧
        IsBinaryVariables s ∧ IsThresholdInRange s) := by
  rw [IsReducedAccuracyFeasible]

@[simp, grind =]
lemma isReducedAccuracyFeasible_iff
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsReducedAccuracyFeasible B A s ↔
      IsPosUpperBigM B s ∧ IsPosPartition s ∧
        IsNegUpperBigM A s ∧ IsNegPartition s ∧
        IsBinaryVariables s ∧ IsThresholdInRange s := by
  rw [isReducedAccuracyFeasible_def]

/-- Reduced feasibility predicate for Recall maximization omitting `\eqref{mi2}`
(`IsPosLowerBigM`) while retaining literal `\eqref{mi5}` (`IsLiteralNegLowerBigM`). -/
def IsReducedRecallFeasible (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  IsPosUpperBigM B s ∧ IsPosPartition s ∧
    IsNegUpperBigM A s ∧ IsLiteralNegLowerBigM A s ∧ IsNegPartition s ∧
    IsBinaryVariables s ∧ IsThresholdInRange s

lemma isReducedRecallFeasible_def
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsReducedRecallFeasible B A s =
      (IsPosUpperBigM B s ∧ IsPosPartition s ∧
        IsNegUpperBigM A s ∧ IsLiteralNegLowerBigM A s ∧ IsNegPartition s ∧
        IsBinaryVariables s ∧ IsThresholdInRange s) := by
  rw [IsReducedRecallFeasible]

@[simp, grind =]
lemma isReducedRecallFeasible_iff
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsReducedRecallFeasible B A s ↔
      IsPosUpperBigM B s ∧ IsPosPartition s ∧
        IsNegUpperBigM A s ∧ IsLiteralNegLowerBigM A s ∧ IsNegPartition s ∧
        IsBinaryVariables s ∧ IsThresholdInRange s := by
  rw [isReducedRecallFeasible_def]

/-- Reduced feasibility predicate for Recall maximization omitting `\eqref{mi2}`
(`IsPosLowerBigM`) while retaining repaired `\eqref{mi5}` (`IsNegLowerBigM`). -/
def IsReducedRecallRepairedFeasible
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  IsPosUpperBigM B s ∧ IsPosPartition s ∧
    IsNegUpperBigM A s ∧ IsNegLowerBigM A s ∧ IsNegPartition s ∧
    IsBinaryVariables s ∧ IsThresholdInRange s

lemma isReducedRecallRepairedFeasible_def
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsReducedRecallRepairedFeasible B A s =
      (IsPosUpperBigM B s ∧ IsPosPartition s ∧
        IsNegUpperBigM A s ∧ IsNegLowerBigM A s ∧ IsNegPartition s ∧
        IsBinaryVariables s ∧ IsThresholdInRange s) := by
  rw [IsReducedRecallRepairedFeasible]

@[simp, grind =]
lemma isReducedRecallRepairedFeasible_iff
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsReducedRecallRepairedFeasible B A s ↔
      IsPosUpperBigM B s ∧ IsPosPartition s ∧
        IsNegUpperBigM A s ∧ IsNegLowerBigM A s ∧ IsNegPartition s ∧
        IsBinaryVariables s ∧ IsThresholdInRange s := by
  rw [isReducedRecallRepairedFeasible_def]

/-- Every `IsIPFeasible` assignment satisfies `IsReducedAccuracyFeasible`. -/
theorem isReducedAccuracyFeasible_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {s : ConfusionAssignment N₁ N₀ K} (h : IsIPFeasible B A s) :
    IsReducedAccuracyFeasible B A s := by
  rw [isIPFeasible_def] at h
  rw [isReducedAccuracyFeasible_def]
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Every `IsLiteralIPFeasible` assignment satisfies `IsReducedAccuracyFeasible`. -/
theorem isReducedAccuracyFeasible_of_isLiteralIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {s : ConfusionAssignment N₁ N₀ K} (h : IsLiteralIPFeasible B A s) :
    IsReducedAccuracyFeasible B A s := by
  rw [isLiteralIPFeasible_def] at h
  rw [isReducedAccuracyFeasible_def]
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Every `IsLiteralIPFeasible` assignment satisfies `IsReducedRecallFeasible`. -/
theorem isReducedRecallFeasible_of_isLiteralIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {s : ConfusionAssignment N₁ N₀ K} (h : IsLiteralIPFeasible B A s) :
    IsReducedRecallFeasible B A s := by
  rw [isLiteralIPFeasible_def] at h
  rw [isReducedRecallFeasible_def]
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Every `IsIPFeasible` assignment satisfies `IsReducedRecallRepairedFeasible`. -/
theorem isReducedRecallRepairedFeasible_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {s : ConfusionAssignment N₁ N₀ K} (h : IsIPFeasible B A s) :
    IsReducedRecallRepairedFeasible B A s := by
  rw [isIPFeasible_def] at h
  rw [isReducedRecallRepairedFeasible_def]
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private lemma posUpperBigM_le_canonical_tPos
    {B : Matrix (Fin N₁) (Fin K) ℝ} (A : Matrix (Fin N₀) (Fin K) ℝ) (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hx : ∀ k, Optimization.IsBinary (s.x k))
    (htBin : ∀ i, Optimization.IsBinary (s.tPos i)) (h1 : IsPosUpperBigM B s)
    (i : Fin N₁) :
    s.tPos i ≤ (canonicalAssignment B A s.x s.threshold).tPos i := by
  rw [isPosUpperBigM_iff] at h1
  simp only [canonicalAssignment_tPos]
  split_ifs with hlt
  · exact (htBin i).le_one
  · obtain ⟨m, _, hm⟩ := exists_nat_posVotes hB hx i
    have hnot : ¬ ((s.threshold : ℝ) < (m : ℝ)) := by simpa [hm] using hlt
    have hle : (m : ℝ) ≤ (s.threshold : ℝ) := not_lt.mp hnot
    have h1i := h1 i
    rw [hm] at h1i
    rcases htBin i with ht | ht
    · rw [ht]
    · rw [ht, sub_self, mul_zero] at h1i
      linarith

private lemma negUpperBigM_le_canonical_tNeg
    (B : Matrix (Fin N₁) (Fin K) ℝ) {A : Matrix (Fin N₀) (Fin K) ℝ} (hA : IsBinaryMatrix A)
    {s : ConfusionAssignment N₁ N₀ K} (hx : ∀ k, Optimization.IsBinary (s.x k))
    (htBin : ∀ j, Optimization.IsBinary (s.tNeg j)) (h4 : IsNegUpperBigM A s)
    (j : Fin N₀) :
    s.tNeg j ≤ (canonicalAssignment B A s.x s.threshold).tNeg j := by
  rw [isNegUpperBigM_iff] at h4
  simp only [canonicalAssignment_tNeg]
  split_ifs with hle
  · exact (htBin j).le_one
  · obtain ⟨m, _, hm⟩ := exists_nat_negVotes hA hx j
    have hnot : ¬ ((m : ℝ) ≤ (s.threshold : ℝ)) := by simpa [hm] using hle
    have hltZ : s.threshold < (m : ℤ) := by exact_mod_cast (not_le.mp hnot)
    have hgeR : (s.threshold : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (by omega : s.threshold + 1 ≤ (m : ℤ))
    have h4j := h4 j
    rw [hm] at h4j
    rcases htBin j with ht | ht
    · rw [ht]
    · rw [ht, sub_self, mul_zero] at h4j
      linarith

private lemma truePositives_lt_canonical_of_not_posLowerBigM
    {B : Matrix (Fin N₁) (Fin K) ℝ} (A : Matrix (Fin N₀) (Fin K) ℝ) (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hx : ∀ k, Optimization.IsBinary (s.x k))
    (htBin : ∀ i, Optimization.IsBinary (s.tPos i)) (h1 : IsPosUpperBigM B s)
    (hL0 : 0 ≤ s.threshold) (hNot2 : ¬ IsPosLowerBigM B s) :
    s.truePositives < (canonicalAssignment B A s.x s.threshold).truePositives := by
  rw [isPosLowerBigM_iff] at hNot2
  push Not at hNot2
  obtain ⟨i₀, hi₀⟩ := hNot2
  have ht0 : s.tPos i₀ = 0 := by
    rcases htBin i₀ with h0 | h1eq
    · exact h0
    · exfalso
      have hle : posVotes B s.x i₀ ≤ (K : ℝ) := posVotes_le_card hB hx i₀
      have hL0R : (0 : ℝ) ≤ (s.threshold : ℝ) := by exact_mod_cast hL0
      rw [h1eq, mul_one] at hi₀
      linarith
  have hlt : (s.threshold : ℝ) < posVotes B s.x i₀ := by
    rw [ht0, mul_zero] at hi₀
    linarith
  have hcan1 : (canonicalAssignment B A s.x s.threshold).tPos i₀ = 1 := by
    simp [canonicalAssignment_tPos, hlt]
  rw [ConfusionAssignment.truePositives_def, ConfusionAssignment.truePositives_def]
  refine Finset.sum_lt_sum
    (fun i _ ↦ posUpperBigM_le_canonical_tPos A hB hx htBin h1 i)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [ht0, hcan1]
  norm_num

private lemma trueNegatives_lt_canonical_of_not_negLowerBigM
    (B : Matrix (Fin N₁) (Fin K) ℝ) {A : Matrix (Fin N₀) (Fin K) ℝ} (hA : IsBinaryMatrix A)
    {s : ConfusionAssignment N₁ N₀ K} (hx : ∀ k, Optimization.IsBinary (s.x k))
    (htBin : ∀ j, Optimization.IsBinary (s.tNeg j)) (h4 : IsNegUpperBigM A s)
    (hLK : s.threshold ≤ (K : ℤ)) (hNot5 : ¬ IsNegLowerBigM A s) :
    s.trueNegatives < (canonicalAssignment B A s.x s.threshold).trueNegatives := by
  rw [isNegLowerBigM_iff] at hNot5
  push Not at hNot5
  obtain ⟨j₀, hj₀⟩ := hNot5
  have ht0 : s.tNeg j₀ = 0 := by
    rcases htBin j₀ with h0 | h1eq
    · exact h0
    · exfalso
      have hnn : 0 ≤ negVotes A s.x j₀ := negVotes_nonneg hA hx j₀
      have hLKR : (s.threshold : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLK
      rw [h1eq, mul_one] at hj₀
      linarith
  have hlt : negVotes A s.x j₀ < (s.threshold : ℝ) + 1 := by
    rw [ht0, mul_zero] at hj₀
    linarith
  obtain ⟨m, _, hm⟩ := exists_nat_negVotes hA hx j₀
  have hltm : (m : ℝ) < (s.threshold : ℝ) + 1 := hm ▸ hlt
  have hmZ : (m : ℤ) < s.threshold + 1 := by exact_mod_cast hltm
  have hle : negVotes A s.x j₀ ≤ (s.threshold : ℝ) := by
    rw [hm]
    exact_mod_cast (by omega : (m : ℤ) ≤ s.threshold)
  have hcan1 : (canonicalAssignment B A s.x s.threshold).tNeg j₀ = 1 := by
    simp [canonicalAssignment_tNeg, hle]
  rw [ConfusionAssignment.trueNegatives_def, ConfusionAssignment.trueNegatives_def]
  refine Finset.sum_lt_sum
    (fun j _ ↦ negUpperBigM_le_canonical_tNeg B hA hx htBin h4 j)
    ⟨j₀, Finset.mem_univ j₀, ?_⟩
  rw [ht0, hcan1]
  norm_num

/-- Any assignment satisfying `IsReducedAccuracyFeasible` can be repaired (fixing `x` and
`threshold`) to an `IsIPFeasible` assignment with at least as large Accuracy objective, proving
redundancy of `\eqref{mi2}` and `\eqref{mi5}` under Accuracy maximization. -/
theorem exists_isIPFeasible_accuracy_ge_of_isReducedAccuracyFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedAccuracyFeasible B A s) :
    ∃ s' : ConfusionAssignment N₁ N₀ K,
      s'.x = s.x ∧ s'.threshold = s.threshold ∧ IsIPFeasible B A s' ∧
        s.evalWeights accuracyWeights ≤ s'.evalWeights accuracyWeights := by
  rw [isReducedAccuracyFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff] at hs
  rcases hs with ⟨h1, _, h4, _, hBin, hL0, hLK⟩
  refine ⟨canonicalAssignment B A s.x s.threshold,
    canonicalAssignment_x B A s.x s.threshold,
    canonicalAssignment_threshold B A s.x s.threshold,
    isIPFeasible_canonicalAssignment hB hA hBin.1 hL0 hLK, ?_⟩
  simp only [ConfusionAssignment.evalWeights_accuracyWeights,
    ConfusionAssignment.truePositives_def, ConfusionAssignment.trueNegatives_def]
  refine add_le_add
    (Finset.sum_le_sum fun i _ ↦
      posUpperBigM_le_canonical_tPos A hB hBin.1 (fun k ↦ (hBin.2.1 k).1) h1 i)
    (Finset.sum_le_sum fun j _ ↦
      negUpperBigM_le_canonical_tNeg B hA hBin.1 (fun k ↦ (hBin.2.2 k).1) h4 j)

/-- Exact maximizer equivalence under Accuracy maximization: a reduced-feasible assignment `s`
maximizes `evalWeights accuracyWeights` over `IsReducedAccuracyFeasible B A` if and only if `s`
satisfies `IsIPFeasible B A` and maximizes `evalWeights accuracyWeights` over `IsIPFeasible B A`. -/
theorem isMaxOn_accuracyWeights_reduced_iff
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedAccuracyFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights accuracyWeights) {y | IsReducedAccuracyFeasible B A y} s ↔
      IsIPFeasible B A s ∧
        IsMaxOn (fun y ↦ y.evalWeights accuracyWeights) {y | IsIPFeasible B A y} s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  constructor
  · intro hMax
    have hs' := hs
    rw [isReducedAccuracyFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff] at hs'
    rcases hs' with ⟨h1, h3, h4, h6, hBin, hL0, hLK⟩
    have hMaxCan := hMax _ (isReducedAccuracyFeasible_of_isIPFeasible
      (isIPFeasible_canonicalAssignment hB hA hBin.1 hL0 hLK))
    simp only [ConfusionAssignment.evalWeights_accuracyWeights] at hMaxCan
    have h2 : IsPosLowerBigM B s := by
      by_contra hNot2
      have hTpLt := truePositives_lt_canonical_of_not_posLowerBigM A hB hBin.1
        (fun i ↦ (hBin.2.1 i).1) h1 hL0 hNot2
      have hTnLe : s.trueNegatives ≤ (canonicalAssignment B A s.x s.threshold).trueNegatives := by
        rw [ConfusionAssignment.trueNegatives_def, ConfusionAssignment.trueNegatives_def]
        exact Finset.sum_le_sum fun j _ ↦
          negUpperBigM_le_canonical_tNeg B hA hBin.1 (fun k ↦ (hBin.2.2 k).1) h4 j
      linarith
    have h5 : IsNegLowerBigM A s := by
      by_contra hNot5
      have hTnLt := trueNegatives_lt_canonical_of_not_negLowerBigM B hA hBin.1
        (fun j ↦ (hBin.2.2 j).1) h4 hLK hNot5
      have hTpLe : s.truePositives ≤ (canonicalAssignment B A s.x s.threshold).truePositives := by
        rw [ConfusionAssignment.truePositives_def, ConfusionAssignment.truePositives_def]
        exact Finset.sum_le_sum fun i _ ↦
          posUpperBigM_le_canonical_tPos A hB hBin.1 (fun k ↦ (hBin.2.1 k).1) h1 i
      linarith
    have hIP : IsIPFeasible B A s := by
      rw [isIPFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff]
      exact ⟨h1, h2, h3, h4, h5, h6, hBin, hL0, hLK⟩
    exact ⟨hIP, fun y hy ↦ hMax y (isReducedAccuracyFeasible_of_isIPFeasible hy)⟩
  · rintro ⟨_, hMaxIP⟩ y hy
    obtain ⟨y', _, _, hyIP, hyLe⟩ :=
      exists_isIPFeasible_accuracy_ge_of_isReducedAccuracyFeasible hB hA hy
    exact hyLe.trans (hMaxIP y' hyIP)

/-- Any assignment satisfying `IsReducedAccuracyFeasible` with `threshold < K` can be repaired
to an `IsLiteralIPFeasible` assignment with at least as large Accuracy objective. -/
theorem exists_isLiteralIPFeasible_accuracy_ge_of_isReducedAccuracyFeasible_of_lt
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedAccuracyFeasible B A s)
    (hLt : s.threshold < (K : ℤ)) :
    ∃ s' : ConfusionAssignment N₁ N₀ K,
      s'.x = s.x ∧ s'.threshold = s.threshold ∧ IsLiteralIPFeasible B A s' ∧
        s.evalWeights accuracyWeights ≤ s'.evalWeights accuracyWeights := by
  obtain ⟨s', hx, hth, hFeas, hObj⟩ :=
    exists_isIPFeasible_accuracy_ge_of_isReducedAccuracyFeasible hB hA hs
  rw [← hth] at hLt
  exact ⟨s', hx, hth, (isLiteralIPFeasible_iff_isIPFeasible_of_lt hA hLt).mpr hFeas, hObj⟩

private noncomputable def recallCanonicalPos
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : ConfusionAssignment N₁ N₀ K :=
  { x := s.x
    tPos := (canonicalAssignment B A s.x s.threshold).tPos
    fNeg := (canonicalAssignment B A s.x s.threshold).fNeg
    tNeg := s.tNeg
    fPos := s.fPos
    threshold := s.threshold }

private lemma posConstraints_recallCanonicalPos
    {B : Matrix (Fin N₁) (Fin K) ℝ} (A : Matrix (Fin N₀) (Fin K) ℝ) (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hx : ∀ k, Optimization.IsBinary (s.x k))
    (hL0 : 0 ≤ s.threshold) (hLK : s.threshold ≤ (K : ℤ)) :
    IsPosUpperBigM B (recallCanonicalPos B A s) ∧
      IsPosLowerBigM B (recallCanonicalPos B A s) ∧
      IsPosPartition (recallCanonicalPos B A s) ∧
      (∀ i : Fin N₁,
        Optimization.IsBinary ((recallCanonicalPos B A s).tPos i) ∧
          Optimization.IsBinary ((recallCanonicalPos B A s).fNeg i)) := by
  have hA0 : IsBinaryMatrix (0 : Matrix (Fin N₀) (Fin K) ℝ) :=
    (isBinaryMatrix_iff _).mpr fun _ _ ↦ Optimization.isBinary_zero
  have hCan := isIPFeasible_canonicalAssignment hB hA0 hx hL0 hLK
  rw [isIPFeasible_def, isPosUpperBigM_iff, isPosLowerBigM_iff, isPosPartition_iff,
    isBinaryVariables_iff] at hCan
  rw [isPosUpperBigM_iff, isPosLowerBigM_iff, isPosPartition_iff]
  simp only [recallCanonicalPos, canonicalAssignment_x, canonicalAssignment_threshold,
    canonicalAssignment_tPos, canonicalAssignment_fNeg] at hCan ⊢
  exact ⟨hCan.1, hCan.2.1, hCan.2.2.1, hCan.2.2.2.2.2.2.1.2.1⟩

private lemma recallCanonicalPos_isLiteralIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) {s : ConfusionAssignment N₁ N₀ K}
    (hs : IsReducedRecallFeasible B A s) :
    IsLiteralIPFeasible B A (recallCanonicalPos B A s) := by
  rw [isReducedRecallFeasible_def, isNegUpperBigM_iff, isLiteralNegLowerBigM_iff,
    isNegPartition_iff, isBinaryVariables_iff, isThresholdInRange_iff] at hs
  rcases hs with ⟨_, _, h4, h5, h6, hBin, hL0, hLK⟩
  obtain ⟨hP1, hP2, hP3, hPBin⟩ := posConstraints_recallCanonicalPos A hB hBin.1 hL0 hLK
  rw [isLiteralIPFeasible_def, isNegUpperBigM_iff, isLiteralNegLowerBigM_iff,
    isNegPartition_iff, isBinaryVariables_iff, isThresholdInRange_iff]
  exact ⟨hP1, hP2, hP3, h4, h5, h6, ⟨hBin.1, hPBin, hBin.2.2⟩, hL0, hLK⟩

private lemma recallCanonicalPos_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) {s : ConfusionAssignment N₁ N₀ K}
    (hs : IsReducedRecallRepairedFeasible B A s) :
    IsIPFeasible B A (recallCanonicalPos B A s) := by
  rw [isReducedRecallRepairedFeasible_def, isNegUpperBigM_iff, isNegLowerBigM_iff,
    isNegPartition_iff, isBinaryVariables_iff, isThresholdInRange_iff] at hs
  rcases hs with ⟨_, _, h4, h5, h6, hBin, hL0, hLK⟩
  obtain ⟨hP1, hP2, hP3, hPBin⟩ := posConstraints_recallCanonicalPos A hB hBin.1 hL0 hLK
  rw [isIPFeasible_def, isNegUpperBigM_iff, isNegLowerBigM_iff,
    isNegPartition_iff, isBinaryVariables_iff, isThresholdInRange_iff]
  exact ⟨hP1, hP2, hP3, h4, h5, h6, ⟨hBin.1, hPBin, hBin.2.2⟩, hL0, hLK⟩

private lemma posLowerBigM_of_le_recallCanonicalPos
    {B : Matrix (Fin N₁) (Fin K) ℝ} (A : Matrix (Fin N₀) (Fin K) ℝ) (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hx : ∀ k, Optimization.IsBinary (s.x k))
    (htBin : ∀ i, Optimization.IsBinary (s.tPos i)) (h1 : IsPosUpperBigM B s)
    (hL0 : 0 ≤ s.threshold)
    (hLe : (recallCanonicalPos B A s).evalWeights recallWeights ≤ s.evalWeights recallWeights) :
    IsPosLowerBigM B s := by
  by_contra hNot2
  have hTpLt := truePositives_lt_canonical_of_not_posLowerBigM A hB hx htBin h1 hL0 hNot2
  have hTpEq : (recallCanonicalPos B A s).truePositives =
      (canonicalAssignment B A s.x s.threshold).truePositives := by
    simp [ConfusionAssignment.truePositives_def, recallCanonicalPos]
  simp only [ConfusionAssignment.evalWeights_recallWeights] at hLe
  linarith

/-- Any assignment satisfying `IsReducedRecallFeasible` can be repaired (fixing `x`, `tNeg`,
`fPos`, and `threshold`) to an `IsLiteralIPFeasible` assignment with at least as large Recall
objective, proving redundancy of `\eqref{mi2}` under Recall maximization. -/
theorem exists_isLiteralIPFeasible_recall_ge_of_isReducedRecallFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedRecallFeasible B A s) :
    ∃ s' : ConfusionAssignment N₁ N₀ K,
      s'.x = s.x ∧ s'.threshold = s.threshold ∧ IsLiteralIPFeasible B A s' ∧
        s.evalWeights recallWeights ≤ s'.evalWeights recallWeights := by
  have hs' := hs
  rw [isReducedRecallFeasible_def, isBinaryVariables_iff] at hs'
  refine ⟨recallCanonicalPos B A s, rfl, rfl, recallCanonicalPos_isLiteralIPFeasible hB hs, ?_⟩
  simp only [ConfusionAssignment.evalWeights_recallWeights, ConfusionAssignment.truePositives_def,
    recallCanonicalPos]
  exact Finset.sum_le_sum fun i _ ↦
    posUpperBigM_le_canonical_tPos A hB hs'.2.2.2.2.2.1.1
      (fun k ↦ (hs'.2.2.2.2.2.1.2.1 k).1) hs'.1 i

/-- Exact maximizer equivalence under Recall maximization on literal IP feasibility: a
`IsReducedRecallFeasible` assignment `s` maximizes `evalWeights recallWeights` over
`IsReducedRecallFeasible B A` if and only if `s` satisfies `IsLiteralIPFeasible B A` and maximizes
`evalWeights recallWeights` over `IsLiteralIPFeasible B A`. -/
theorem isMaxOn_recallWeights_reduced_iff
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedRecallFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights recallWeights) {y | IsReducedRecallFeasible B A y} s ↔
      IsLiteralIPFeasible B A s ∧
        IsMaxOn (fun y ↦ y.evalWeights recallWeights) {y | IsLiteralIPFeasible B A y} s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  constructor
  · intro hMax
    have hs' := hs
    rw [isReducedRecallFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff] at hs'
    rcases hs' with ⟨h1, h3, h4, h5, h6, hBin, hL0, hLK⟩
    have h2 := posLowerBigM_of_le_recallCanonicalPos A hB hBin.1 (fun i ↦ (hBin.2.1 i).1) h1 hL0
      (hMax _ (isReducedRecallFeasible_of_isLiteralIPFeasible
        (recallCanonicalPos_isLiteralIPFeasible hB hs)))
    have hLit : IsLiteralIPFeasible B A s := by
      rw [isLiteralIPFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff]
      exact ⟨h1, h2, h3, h4, h5, h6, hBin, hL0, hLK⟩
    exact ⟨hLit, fun y hy ↦ hMax y (isReducedRecallFeasible_of_isLiteralIPFeasible hy)⟩
  · rintro ⟨_, hMaxLit⟩ y hy
    obtain ⟨y', _, _, hyLit, hyLe⟩ :=
      exists_isLiteralIPFeasible_recall_ge_of_isReducedRecallFeasible hB hy
    exact hyLe.trans (hMaxLit y' hyLit)

/-- Any assignment satisfying `IsReducedRecallRepairedFeasible` can be repaired to an
`IsIPFeasible` assignment with at least as large Recall objective. -/
theorem exists_isIPFeasible_recall_ge_of_isReducedRecallRepairedFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedRecallRepairedFeasible B A s) :
    ∃ s' : ConfusionAssignment N₁ N₀ K,
      s'.x = s.x ∧ s'.threshold = s.threshold ∧ IsIPFeasible B A s' ∧
        s.evalWeights recallWeights ≤ s'.evalWeights recallWeights := by
  have hs' := hs
  rw [isReducedRecallRepairedFeasible_def, isBinaryVariables_iff] at hs'
  refine ⟨recallCanonicalPos B A s, rfl, rfl, recallCanonicalPos_isIPFeasible hB hs, ?_⟩
  simp only [ConfusionAssignment.evalWeights_recallWeights, ConfusionAssignment.truePositives_def,
    recallCanonicalPos]
  exact Finset.sum_le_sum fun i _ ↦
    posUpperBigM_le_canonical_tPos A hB hs'.2.2.2.2.2.1.1
      (fun k ↦ (hs'.2.2.2.2.2.1.2.1 k).1) hs'.1 i

/-- Exact maximizer equivalence under Recall maximization on repaired IP feasibility: a
`IsReducedRecallRepairedFeasible` assignment `s` maximizes `evalWeights recallWeights` over
`IsReducedRecallRepairedFeasible B A` if and only if `s` satisfies `IsIPFeasible B A` and
maximizes `evalWeights recallWeights` over `IsIPFeasible B A`. -/
theorem isMaxOn_recallWeights_reducedRepaired_iff
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedRecallRepairedFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights recallWeights)
        {y | IsReducedRecallRepairedFeasible B A y} s ↔
      IsIPFeasible B A s ∧
        IsMaxOn (fun y ↦ y.evalWeights recallWeights) {y | IsIPFeasible B A y} s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  constructor
  · intro hMax
    have hs' := hs
    rw [isReducedRecallRepairedFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff] at hs'
    rcases hs' with ⟨h1, h3, h4, h5, h6, hBin, hL0, hLK⟩
    have h2 := posLowerBigM_of_le_recallCanonicalPos A hB hBin.1 (fun i ↦ (hBin.2.1 i).1) h1 hL0
      (hMax _ (isReducedRecallRepairedFeasible_of_isIPFeasible
        (recallCanonicalPos_isIPFeasible hB hs)))
    have hIP : IsIPFeasible B A s := by
      rw [isIPFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff]
      exact ⟨h1, h2, h3, h4, h5, h6, hBin, hL0, hLK⟩
    exact ⟨hIP, fun y hy ↦ hMax y (isReducedRecallRepairedFeasible_of_isIPFeasible hy)⟩
  · rintro ⟨_, hMaxIP⟩ y hy
    obtain ⟨y', _, _, hyIP, hyLe⟩ :=
      exists_isIPFeasible_recall_ge_of_isReducedRecallRepairedFeasible hB hy
    exact hyLe.trans (hMaxIP y' hyIP)

private lemma thetaWeights_wTPos_pos {N₁ N₀ : ℕ} (hN₀ : 0 < N₀) :
    0 < (thetaWeights N₁ N₀).wTPos := by
  have hN : 0 < N₀ + N₁ := Nat.add_pos_left hN₀ N₁
  have hN₀R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hNR : (0 : ℝ) < ((N₀ + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  rw [thetaWeights_wTPos, one_sub_imbalanceLevel hN]
  positivity

private lemma thetaWeights_wTNeg_pos {N₁ N₀ : ℕ} (hN₁ : 0 < N₁) :
    0 < (thetaWeights N₁ N₀).wTNeg := by
  have hN : 0 < N₀ + N₁ := Nat.add_pos_right N₀ hN₁
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hNR : (0 : ℝ) < ((N₀ + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  rw [thetaWeights_wTNeg, imbalanceLevel_def]
  positivity

private lemma evalWeights_thetaWeights_eq_wTPos_wTNeg
    (s : ConfusionAssignment N₁ N₀ K) :
    s.evalWeights (thetaWeights N₁ N₀) =
      (thetaWeights N₁ N₀).wTPos * s.truePositives +
        (thetaWeights N₁ N₀).wTNeg * s.trueNegatives := by
  rw [ConfusionAssignment.evalWeights_eq_counts]
  simp only [thetaWeights_wFNeg, thetaWeights_wFPos, zero_mul, add_zero]

private lemma exists_isIPFeasible_thetaWeights_ge_of_isReducedAccuracyFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A) (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedAccuracyFeasible B A s) :
    ∃ s' : ConfusionAssignment N₁ N₀ K,
      s'.x = s.x ∧ s'.threshold = s.threshold ∧ IsIPFeasible B A s' ∧
        s.evalWeights (thetaWeights N₁ N₀) ≤ s'.evalWeights (thetaWeights N₁ N₀) := by
  rw [isReducedAccuracyFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff] at hs
  rcases hs with ⟨h1, _, h4, _, hBin, hL0, hLK⟩
  refine ⟨canonicalAssignment B A s.x s.threshold,
    canonicalAssignment_x B A s.x s.threshold,
    canonicalAssignment_threshold B A s.x s.threshold,
    isIPFeasible_canonicalAssignment hB hA hBin.1 hL0 hLK, ?_⟩
  rw [evalWeights_thetaWeights_eq_wTPos_wTNeg, evalWeights_thetaWeights_eq_wTPos_wTNeg]
  have hPosLe : s.truePositives ≤ (canonicalAssignment B A s.x s.threshold).truePositives := by
    rw [ConfusionAssignment.truePositives_def, ConfusionAssignment.truePositives_def]
    exact Finset.sum_le_sum fun i _ ↦
      posUpperBigM_le_canonical_tPos A hB hBin.1 (fun k ↦ (hBin.2.1 k).1) h1 i
  have hNegLe : s.trueNegatives ≤ (canonicalAssignment B A s.x s.threshold).trueNegatives := by
    rw [ConfusionAssignment.trueNegatives_def, ConfusionAssignment.trueNegatives_def]
    exact Finset.sum_le_sum fun j _ ↦
      negUpperBigM_le_canonical_tNeg B hA hBin.1 (fun k ↦ (hBin.2.2 k).1) h4 j
  have hwPos : 0 ≤ (thetaWeights N₁ N₀).wTPos := (thetaWeights_wTPos_pos hN₀).le
  have hwNeg : 0 ≤ (thetaWeights N₁ N₀).wTNeg := (thetaWeights_wTNeg_pos hN₁).le
  exact add_le_add (mul_le_mul_of_nonneg_left hPosLe hwPos) (mul_le_mul_of_nonneg_left hNegLe hwNeg)

/-- Exact maximizer equivalence under $\theta$-weighted maximization: a reduced-feasible assignment
`s` maximizes `evalWeights (thetaWeights N₁ N₀)` over `IsReducedAccuracyFeasible B A` if and only if
`s` satisfies `IsIPFeasible B A` and maximizes `evalWeights (thetaWeights N₁ N₀)` over
`IsIPFeasible B A`. -/
theorem isMaxOn_thetaWeights_reduced_iff
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A) (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsReducedAccuracyFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights (thetaWeights N₁ N₀))
        {y | IsReducedAccuracyFeasible B A y} s ↔
      IsIPFeasible B A s ∧
        IsMaxOn (fun y ↦ y.evalWeights (thetaWeights N₁ N₀)) {y | IsIPFeasible B A y} s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  constructor
  · intro hMax
    have hs' := hs
    rw [isReducedAccuracyFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff] at hs'
    rcases hs' with ⟨h1, h3, h4, h6, hBin, hL0, hLK⟩
    have hMaxCan := hMax _ (isReducedAccuracyFeasible_of_isIPFeasible
      (isIPFeasible_canonicalAssignment hB hA hBin.1 hL0 hLK))
    rw [evalWeights_thetaWeights_eq_wTPos_wTNeg, evalWeights_thetaWeights_eq_wTPos_wTNeg] at hMaxCan
    have hwPos : 0 < (thetaWeights N₁ N₀).wTPos := thetaWeights_wTPos_pos hN₀
    have hwNeg : 0 < (thetaWeights N₁ N₀).wTNeg := thetaWeights_wTNeg_pos hN₁
    have h2 : IsPosLowerBigM B s := by
      by_contra hNot2
      have hTpLt := truePositives_lt_canonical_of_not_posLowerBigM A hB hBin.1
        (fun i ↦ (hBin.2.1 i).1) h1 hL0 hNot2
      have hTnLe : s.trueNegatives ≤ (canonicalAssignment B A s.x s.threshold).trueNegatives := by
        rw [ConfusionAssignment.trueNegatives_def, ConfusionAssignment.trueNegatives_def]
        exact Finset.sum_le_sum fun j _ ↦
          negUpperBigM_le_canonical_tNeg B hA hBin.1 (fun k ↦ (hBin.2.2 k).1) h4 j
      have hMul1 : (thetaWeights N₁ N₀).wTPos * s.truePositives <
          (thetaWeights N₁ N₀).wTPos * (canonicalAssignment B A s.x s.threshold).truePositives :=
        mul_lt_mul_of_pos_left hTpLt hwPos
      have hMul2 : (thetaWeights N₁ N₀).wTNeg * s.trueNegatives ≤
          (thetaWeights N₁ N₀).wTNeg * (canonicalAssignment B A s.x s.threshold).trueNegatives :=
        mul_le_mul_of_nonneg_left hTnLe hwNeg.le
      linarith
    have h5 : IsNegLowerBigM A s := by
      by_contra hNot5
      have hTnLt := trueNegatives_lt_canonical_of_not_negLowerBigM B hA hBin.1
        (fun j ↦ (hBin.2.2 j).1) h4 hLK hNot5
      have hTpLe : s.truePositives ≤ (canonicalAssignment B A s.x s.threshold).truePositives := by
        rw [ConfusionAssignment.truePositives_def, ConfusionAssignment.truePositives_def]
        exact Finset.sum_le_sum fun i _ ↦
          posUpperBigM_le_canonical_tPos A hB hBin.1 (fun k ↦ (hBin.2.1 k).1) h1 i
      have hMul1 : (thetaWeights N₁ N₀).wTPos * s.truePositives ≤
          (thetaWeights N₁ N₀).wTPos * (canonicalAssignment B A s.x s.threshold).truePositives :=
        mul_le_mul_of_nonneg_left hTpLe hwPos.le
      have hMul2 : (thetaWeights N₁ N₀).wTNeg * s.trueNegatives <
          (thetaWeights N₁ N₀).wTNeg * (canonicalAssignment B A s.x s.threshold).trueNegatives :=
        mul_lt_mul_of_pos_left hTnLt hwNeg
      linarith
    have hIP : IsIPFeasible B A s := by
      rw [isIPFeasible_def, isBinaryVariables_iff, isThresholdInRange_iff]
      exact ⟨h1, h2, h3, h4, h5, h6, hBin, hL0, hLK⟩
    exact ⟨hIP, fun y hy ↦ hMax y (isReducedAccuracyFeasible_of_isIPFeasible hy)⟩
  · rintro ⟨_, hMaxIP⟩ y hy
    obtain ⟨y', _, _, hyIP, hyLe⟩ :=
      exists_isIPFeasible_thetaWeights_ge_of_isReducedAccuracyFeasible hB hA hN₁ hN₀ hy
    exact hyLe.trans (hMaxIP y' hyIP)

end ConstraintRedundancy

/-! ### Balanced Accuracy Equivalence (`Theorem 1`, ) -/

section BalancedAccuracyTheorem

variable {N₁ N₀ K : ℕ}

/-- Exact scaling identity between the imbalanced $\theta$-weighted objective `z` and balanced
accuracy `BA`: `z = (2 * N₀ * N₁ / (N₀ + N₁)) * BA` whenever `0 < N₁`, `0 < N₀`, and
`s` satisfies the confusion-matrix partition constraints `\eqref{mi3}` and `\eqref{mi6}`. -/
theorem evalWeights_thetaWeights_eq {s : ConfusionAssignment N₁ N₀ K}
    (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    (hPos : IsPosPartition s) (hNeg : IsNegPartition s) :
    s.evalWeights (thetaWeights N₁ N₀) =
      (2 * (N₀ : ℝ) * (N₁ : ℝ) / ((N₀ + N₁ : ℕ) : ℝ)) * s.balancedAccuracy := by
  have hN : 0 < N₀ + N₁ := Nat.add_pos_left hN₀ N₁
  rw [ConfusionAssignment.evalWeights_eq_counts]
  simp only [thetaWeights_wTPos, thetaWeights_wFNeg, thetaWeights_wTNeg, thetaWeights_wFPos,
    zero_mul, add_zero]
  rw [one_sub_imbalanceLevel hN, imbalanceLevel_def,
    ConfusionAssignment.balancedAccuracy_eq_div hPos hNeg]
  have hN₁R : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN₁)
  have hN₀R : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN₀)
  have hNR : ((N₀ + N₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  field_simp [hN₁R, hN₀R, hNR]

/-- Order equivalence between the $\theta$-weighted objective and balanced accuracy on any pair
of assignments satisfying `\eqref{mi3}` and `\eqref{mi6}` when `0 < N₁` and `0 < N₀`. -/
theorem evalWeights_thetaWeights_le_iff_balancedAccuracy_le
    {s₁ s₂ : ConfusionAssignment N₁ N₀ K} (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    (hPos₁ : IsPosPartition s₁) (hNeg₁ : IsNegPartition s₁)
    (hPos₂ : IsPosPartition s₂) (hNeg₂ : IsNegPartition s₂) :
    s₁.evalWeights (thetaWeights N₁ N₀) ≤ s₂.evalWeights (thetaWeights N₁ N₀) ↔
      s₁.balancedAccuracy ≤ s₂.balancedAccuracy := by
  rw [evalWeights_thetaWeights_eq hN₁ hN₀ hPos₁ hNeg₁,
    evalWeights_thetaWeights_eq hN₁ hN₀ hPos₂ hNeg₂]
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₀R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hNR : (0 : ℝ) < ((N₀ + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left hN₀ N₁)
  have hScale : 0 < 2 * (N₀ : ℝ) * (N₁ : ℝ) / ((N₀ + N₁ : ℕ) : ℝ) := by positivity
  exact mul_le_mul_iff_right₀ hScale

/-- Strict order equivalence between the $\theta$-weighted objective and balanced accuracy. -/
theorem evalWeights_thetaWeights_lt_iff_balancedAccuracy_lt
    {s₁ s₂ : ConfusionAssignment N₁ N₀ K} (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    (hPos₁ : IsPosPartition s₁) (hNeg₁ : IsNegPartition s₁)
    (hPos₂ : IsPosPartition s₂) (hNeg₂ : IsNegPartition s₂) :
    s₁.evalWeights (thetaWeights N₁ N₀) < s₂.evalWeights (thetaWeights N₁ N₀) ↔
      s₁.balancedAccuracy < s₂.balancedAccuracy := by
  rw [evalWeights_thetaWeights_eq hN₁ hN₀ hPos₁ hNeg₁,
    evalWeights_thetaWeights_eq hN₁ hN₀ hPos₂ hNeg₂]
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₀R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hNR : (0 : ℝ) < ((N₀ + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left hN₀ N₁)
  have hScale : 0 < 2 * (N₀ : ℝ) * (N₁ : ℝ) / ((N₀ + N₁ : ℕ) : ℝ) := by positivity
  exact mul_lt_mul_iff_right₀ hScale

/-- Theorem 1: Maximizing the $\theta$-weighted configuration is equivalent
to maximizing balanced accuracy over any feasible set `F` of confusion-matrix assignments
satisfying the partition constraints `\eqref{mi3}` and `\eqref{mi6}`. -/
theorem isMaxOn_thetaWeights_iff_isMaxOn_balancedAccuracy
    {F : Set (ConfusionAssignment N₁ N₀ K)} (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    (hPart : ∀ y ∈ F, IsPosPartition y ∧ IsNegPartition y)
    {s : ConfusionAssignment N₁ N₀ K} (hs : s ∈ F) :
    IsMaxOn (fun y ↦ y.evalWeights (thetaWeights N₁ N₀)) F s ↔
      IsMaxOn ConfusionAssignment.balancedAccuracy F s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  exact forall₂_congr fun y hy ↦
    evalWeights_thetaWeights_le_iff_balancedAccuracy_le hN₁ hN₀
      (hPart y hy).1 (hPart y hy).2 (hPart s hs).1 (hPart s hs).2

/-- Specialization of Theorem 1 to the integer programming feasible set
`{y | IsIPFeasible B A y}` defined by `\eqref{mi1}`–`\eqref{mi11}` with Big-$M = K + 1$. -/
theorem isMaxOn_thetaWeights_iff_balancedAccuracy_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsIPFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights (thetaWeights N₁ N₀)) {y | IsIPFeasible B A y} s ↔
      IsMaxOn ConfusionAssignment.balancedAccuracy {y | IsIPFeasible B A y} s := by
  refine isMaxOn_thetaWeights_iff_isMaxOn_balancedAccuracy (F := {y | IsIPFeasible B A y})
    hN₁ hN₀ (fun _ hy ↦ ?_) hs
  rw [Set.mem_ofPred_eq, isIPFeasible_def] at hy
  exact ⟨hy.2.2.1, hy.2.2.2.2.2.1⟩

/-- Specialization of Theorem 1 to the literal integer programming feasible set
`{y | IsLiteralIPFeasible B A y}` defined by `\eqref{mi1}`–`\eqref{mi11}`. -/
theorem isMaxOn_thetaWeights_iff_balancedAccuracy_of_isLiteralIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsLiteralIPFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights (thetaWeights N₁ N₀)) {y | IsLiteralIPFeasible B A y} s ↔
      IsMaxOn ConfusionAssignment.balancedAccuracy {y | IsLiteralIPFeasible B A y} s := by
  refine isMaxOn_thetaWeights_iff_isMaxOn_balancedAccuracy
    (F := {y | IsLiteralIPFeasible B A y}) hN₁ hN₀ (fun _ hy ↦ ?_) hs
  rw [Set.mem_ofPred_eq, isLiteralIPFeasible_def] at hy
  exact ⟨hy.2.2.1, hy.2.2.2.2.2.1⟩

/-- Specialization of Theorem 1 expressing equivalence between maximizing
the $\theta$-weighted objective and maximizing canonical `ConfusionMatrix.balancedAccuracy` over
`{y | IsIPFeasible B A y}`. -/
theorem isMaxOn_thetaWeights_iff_toConfusionMatrix_balancedAccuracy_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN₁ : 0 < N₁) (hN₀ : 0 < N₀)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsIPFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights (thetaWeights N₁ N₀)) {y | IsIPFeasible B A y} s ↔
      IsMaxOn (fun y ↦ y.toConfusionMatrix.balancedAccuracy) {y | IsIPFeasible B A y} s := by
  rw [isMaxOn_thetaWeights_iff_balancedAccuracy_of_isIPFeasible hN₁ hN₀ hs]
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  refine forall₂_congr fun y hy ↦ ?_
  have hs' := hs
  rw [isIPFeasible_def] at hy hs'
  rw [ConfusionAssignment.toConfusionMatrix_balancedAccuracy hy.2.2.2.2.2.2.1,
    ConfusionAssignment.toConfusionMatrix_balancedAccuracy hs'.2.2.2.2.2.2.1]

/-- Equivalence between maximizing the Accuracy-weighted objective and maximizing
`ConfusionAssignment.accuracy` over `{y | IsIPFeasible B A y}` when `0 < N₀ + N₁`. -/
theorem isMaxOn_accuracyWeights_iff_accuracy_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN : 0 < N₀ + N₁) {s : ConfusionAssignment N₁ N₀ K} :
    IsMaxOn (fun y ↦ y.evalWeights accuracyWeights) {y | IsIPFeasible B A y} s ↔
      IsMaxOn ConfusionAssignment.accuracy {y | IsIPFeasible B A y} s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  exact forall₂_congr fun _ _ ↦
    (ConfusionAssignment.accuracy_le_iff_evalWeights_accuracyWeights_le hN).symm

/-- Equivalence between maximizing the Accuracy-weighted objective and maximizing canonical
`ConfusionMatrix.accuracy` over `{y | IsIPFeasible B A y}` when `0 < N₀ + N₁`. -/
theorem isMaxOn_accuracyWeights_iff_toConfusionMatrix_accuracy_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN : 0 < N₀ + N₁) {s : ConfusionAssignment N₁ N₀ K} (hs : IsIPFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights accuracyWeights) {y | IsIPFeasible B A y} s ↔
      IsMaxOn (fun y ↦ y.toConfusionMatrix.accuracy) {y | IsIPFeasible B A y} s := by
  rw [isMaxOn_accuracyWeights_iff_accuracy_of_isIPFeasible hN]
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  refine forall₂_congr fun y hy ↦ ?_
  have hs' := hs
  rw [isIPFeasible_def] at hy hs'
  rw [ConfusionAssignment.toConfusionMatrix_accuracy hy.2.2.2.2.2.2.1 hy.2.2.1 hy.2.2.2.2.2.1,
    ConfusionAssignment.toConfusionMatrix_accuracy hs'.2.2.2.2.2.2.1 hs'.2.2.1 hs'.2.2.2.2.2.1]

/-- Equivalence between maximizing the Recall-weighted objective and maximizing
`ConfusionAssignment.recallScore` over `{y | IsIPFeasible B A y}` when `0 < N₁`. -/
theorem isMaxOn_recallWeights_iff_recallScore_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN₁ : 0 < N₁) {s : ConfusionAssignment N₁ N₀ K} (hs : IsIPFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights recallWeights) {y | IsIPFeasible B A y} s ↔
      IsMaxOn ConfusionAssignment.recallScore {y | IsIPFeasible B A y} s := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  refine forall₂_congr fun y hy ↦ ?_
  have hs' := hs
  rw [isIPFeasible_def] at hy hs'
  exact (ConfusionAssignment.recallScore_le_iff_evalWeights_recallWeights_le
    hN₁ hy.2.2.1 hs'.2.2.1).symm

/-- Equivalence between maximizing the Recall-weighted objective and maximizing canonical
`ConfusionMatrix.truePositiveRate` over `{y | IsIPFeasible B A y}` when `0 < N₁`. -/
theorem isMaxOn_recallWeights_iff_toConfusionMatrix_truePositiveRate_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hN₁ : 0 < N₁) {s : ConfusionAssignment N₁ N₀ K} (hs : IsIPFeasible B A s) :
    IsMaxOn (fun y ↦ y.evalWeights recallWeights) {y | IsIPFeasible B A y} s ↔
      IsMaxOn (fun y ↦ y.toConfusionMatrix.truePositiveRate) {y | IsIPFeasible B A y} s := by
  rw [isMaxOn_recallWeights_iff_recallScore_of_isIPFeasible hN₁ hs]
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  refine forall₂_congr fun y hy ↦ ?_
  have hs' := hs
  rw [isIPFeasible_def] at hy hs'
  rw [ConfusionAssignment.toConfusionMatrix_truePositiveRate hy.2.2.2.2.2.2.1,
    ConfusionAssignment.toConfusionMatrix_truePositiveRate hs'.2.2.2.2.2.2.1]

end BalancedAccuracyTheorem

end Papers.arxiv_2205_01088
