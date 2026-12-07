module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcelo Antônio Mendes Bastos, Humberto Brandão César de Oliveira, and Cristiano Arbex Valle,
"Ensemble pruning via an integer programming approach with diversity constraints",
arXiv:2205.01088 (v1), https://arxiv.org/abs/2205.01088. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Binary Ensemble Pruning (`arXiv:2205.01088v1`)

Defines the binary prediction matrices, ensemble vote counts, confusion-matrix decision
variables, Big-$M$ threshold constraints, and objective weight structure of Bastos,
de Oliveira, and Valle, *"Ensemble pruning via an integer programming approach with diversity
constraints"* (`arXiv:2205.01088v1`).
-/

public section

namespace Papers.arxiv_2205_01088

open Optimization

section MatricesAndVotes

/-- A real matrix `M` is binary if every entry belongs to `{0, 1}`. -/
def IsBinaryMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, IsBinary (M i j)

@[simp, grind =]
lemma isBinaryMatrix_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMatrix M ↔ ∀ i j, IsBinary (M i j) := by
  rw [IsBinaryMatrix]

/-- Number of selected classifiers `S = ∑ k, x k` in an ensemble selection vector `x`. -/
def selectedCount {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, x k

lemma selectedCount_def {K : ℕ} (x : Fin K → ℝ) :
    selectedCount x = ∑ k : Fin K, x k := by
  rw [selectedCount]

/-- Selected classifier subset `S = {k | x k = 1}` induced by selection vector `x`. -/
noncomputable def selectedSet {K : ℕ} (x : Fin K → ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ x k = 1

@[simp]
lemma mem_selectedSet_iff {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    k ∈ selectedSet x ↔ x k = 1 := by
  simp [selectedSet]

/-- Number of selected classifiers predicting positive on positive sample `i ∈ Fin N₁`. -/
def posVotes {N₁ K : ℕ} (B : Matrix (Fin N₁) (Fin K) ℝ) (x : Fin K → ℝ) (i : Fin N₁) : ℝ :=
  ∑ k : Fin K, x k * B i k

lemma posVotes_def {N₁ K : ℕ} (B : Matrix (Fin N₁) (Fin K) ℝ) (x : Fin K → ℝ) (i : Fin N₁) :
    posVotes B x i = ∑ k : Fin K, x k * B i k := by
  rw [posVotes]

/-- Number of selected classifiers predicting positive (mistakenly) on negative sample `j`. -/
def negVotes {N₀ K : ℕ} (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (j : Fin N₀) : ℝ :=
  ∑ k : Fin K, x k * A j k

lemma negVotes_def {N₀ K : ℕ} (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (j : Fin N₀) :
    negVotes A x j = ∑ k : Fin K, x k * A j k := by
  rw [negVotes]

end MatricesAndVotes

/-- Decision variables for the ensemble-pruning integer program (`\eqref{mi7}`–`\eqref{mi11}`). -/
@[ext]
structure ConfusionAssignment (N₁ N₀ K : ℕ) where
  /-- Binary indicator `x k = 1` if classifier `k` is selected in the pruned ensemble. -/
  x : Fin K → ℝ
  /-- Binary indicator `tPos i = 1` if positive data point `i` is classified positive (`T⁺`). -/
  tPos : Fin N₁ → ℝ
  /-- Binary indicator `fNeg i = 1` if positive data point `i` is classified negative (`F⁻`). -/
  fNeg : Fin N₁ → ℝ
  /-- Binary indicator `tNeg j = 1` if negative data point `j` is classified negative (`T⁻`). -/
  tNeg : Fin N₀ → ℝ
  /-- Binary indicator `fPos j = 1` if negative data point `j` is classified positive (`F⁺`). -/
  fPos : Fin N₀ → ℝ
  /-- Integer voting threshold `L` above which a sample is classified as positive. -/
  threshold : ℤ

namespace ConfusionAssignment

variable {N₁ N₀ K : ℕ}

/-- Total true positive classifications `T⁺ = ∑ i, tPos i`. -/
def truePositives (s : ConfusionAssignment N₁ N₀ K) : ℝ := ∑ i : Fin N₁, s.tPos i

/-- Total false negative classifications `F⁻ = ∑ i, fNeg i`. -/
def falseNegatives (s : ConfusionAssignment N₁ N₀ K) : ℝ := ∑ i : Fin N₁, s.fNeg i

/-- Total true negative classifications `T⁻ = ∑ j, tNeg j`. -/
def trueNegatives (s : ConfusionAssignment N₁ N₀ K) : ℝ := ∑ j : Fin N₀, s.tNeg j

/-- Total false positive classifications `F⁺ = ∑ j, fPos j`. -/
def falsePositives (s : ConfusionAssignment N₁ N₀ K) : ℝ := ∑ j : Fin N₀, s.fPos j

lemma truePositives_def (s : ConfusionAssignment N₁ N₀ K) :
    s.truePositives = ∑ i : Fin N₁, s.tPos i := by rw [truePositives]

lemma falseNegatives_def (s : ConfusionAssignment N₁ N₀ K) :
    s.falseNegatives = ∑ i : Fin N₁, s.fNeg i := by rw [falseNegatives]

lemma trueNegatives_def (s : ConfusionAssignment N₁ N₀ K) :
    s.trueNegatives = ∑ j : Fin N₀, s.tNeg j := by rw [trueNegatives]

lemma falsePositives_def (s : ConfusionAssignment N₁ N₀ K) :
    s.falsePositives = ∑ j : Fin N₀, s.fPos j := by rw [falsePositives]

/-- Weighted confusion-matrix objective function `\eqref{miobjective}`. -/
def weightedObj (s : ConfusionAssignment N₁ N₀ K) (wTPos wFNeg wTNeg wFPos : ℝ) : ℝ :=
  ∑ i : Fin N₁, (wTPos * s.tPos i + wFNeg * s.fNeg i) +
    ∑ j : Fin N₀, (wTNeg * s.tNeg j + wFPos * s.fPos j)

lemma weightedObj_def (s : ConfusionAssignment N₁ N₀ K) (wTPos wFNeg wTNeg wFPos : ℝ) :
    s.weightedObj wTPos wFNeg wTNeg wFPos =
      ∑ i : Fin N₁, (wTPos * s.tPos i + wFNeg * s.fNeg i) +
        ∑ j : Fin N₀, (wTNeg * s.tNeg j + wFPos * s.fPos j) := by
  rw [weightedObj]

end ConfusionAssignment

section Constraints

variable {N₁ N₀ K : ℕ}

/-- Positive-sample lower Big-$M$ constraint `\eqref{mi1}`. -/
def IsPosUpperBigM (B : Matrix (Fin N₁) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ i : Fin N₁, ((s.threshold : ℝ) + 1) - posVotes B s.x i ≤ ((K : ℝ) + 1) * (1 - s.tPos i)

/-- Positive-sample upper Big-$M$ constraint `\eqref{mi2}`. -/
def IsPosLowerBigM (B : Matrix (Fin N₁) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ i : Fin N₁, posVotes B s.x i - (s.threshold : ℝ) ≤ ((K : ℝ) + 1) * s.tPos i

/-- Positive-sample partition constraint `\eqref{mi3}`: `tPos i + fNeg i = 1`. -/
def IsPosPartition (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ i : Fin N₁, s.tPos i + s.fNeg i = 1

/-- Negative-sample upper Big-$M$ constraint `\eqref{mi4}`. -/
def IsNegUpperBigM (A : Matrix (Fin N₀) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ j : Fin N₀, negVotes A s.x j - (s.threshold : ℝ) ≤ (K : ℝ) * (1 - s.tNeg j)

/-- Literal printed negative-sample lower Big-$M$ constraint `\eqref{mi5}` (with `K`). -/
def IsLiteralNegLowerBigM (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ j : Fin N₀, ((s.threshold : ℝ) + 1) - negVotes A s.x j ≤ (K : ℝ) * s.tNeg j

/-- Repaired negative-sample lower Big-$M$ constraint `\eqref{mi5}` (with `K + 1`). -/
def IsNegLowerBigM (A : Matrix (Fin N₀) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ j : Fin N₀, ((s.threshold : ℝ) + 1) - negVotes A s.x j ≤ ((K : ℝ) + 1) * s.tNeg j

/-- Negative-sample partition constraint `\eqref{mi6}`: `fPos j + tNeg j = 1`. -/
def IsNegPartition (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  ∀ j : Fin N₀, s.fPos j + s.tNeg j = 1

/-- Binary integrality constraints `\eqref{mi7}`–`\eqref{mi9}` on all decision variables. -/
def IsBinaryVariables (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  (∀ k : Fin K, IsBinary (s.x k)) ∧
    (∀ i : Fin N₁, IsBinary (s.tPos i) ∧ IsBinary (s.fNeg i)) ∧
    (∀ j : Fin N₀, IsBinary (s.tNeg j) ∧ IsBinary (s.fPos j))

/-- Threshold bounds `\eqref{mi10}`–`\eqref{mi11}`: `0 ≤ threshold ≤ K`. -/
def IsThresholdInRange (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  0 ≤ s.threshold ∧ s.threshold ≤ (K : ℤ)

@[simp, grind =]
lemma isPosUpperBigM_iff (B : Matrix (Fin N₁) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) :
    IsPosUpperBigM B s ↔ ∀ i : Fin N₁,
      ((s.threshold : ℝ) + 1) - posVotes B s.x i ≤ ((K : ℝ) + 1) * (1 - s.tPos i) := by
  rw [IsPosUpperBigM]

@[simp, grind =]
lemma isPosLowerBigM_iff (B : Matrix (Fin N₁) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) :
    IsPosLowerBigM B s ↔
      ∀ i : Fin N₁, posVotes B s.x i - (s.threshold : ℝ) ≤ ((K : ℝ) + 1) * s.tPos i := by
  rw [IsPosLowerBigM]

@[simp, grind =]
lemma isPosPartition_iff (s : ConfusionAssignment N₁ N₀ K) :
    IsPosPartition s ↔ ∀ i : Fin N₁, s.tPos i + s.fNeg i = 1 := by rw [IsPosPartition]

@[simp, grind =]
lemma isNegUpperBigM_iff (A : Matrix (Fin N₀) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) :
    IsNegUpperBigM A s ↔
      ∀ j : Fin N₀, negVotes A s.x j - (s.threshold : ℝ) ≤ (K : ℝ) * (1 - s.tNeg j) := by
  rw [IsNegUpperBigM]

@[simp, grind =]
lemma isLiteralNegLowerBigM_iff (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsLiteralNegLowerBigM A s ↔
      ∀ j : Fin N₀, ((s.threshold : ℝ) + 1) - negVotes A s.x j ≤ (K : ℝ) * s.tNeg j := by
  rw [IsLiteralNegLowerBigM]

@[simp, grind =]
lemma isNegLowerBigM_iff (A : Matrix (Fin N₀) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) :
    IsNegLowerBigM A s ↔ ∀ j : Fin N₀,
      ((s.threshold : ℝ) + 1) - negVotes A s.x j ≤ ((K : ℝ) + 1) * s.tNeg j := by
  rw [IsNegLowerBigM]

@[simp, grind =]
lemma isNegPartition_iff (s : ConfusionAssignment N₁ N₀ K) :
    IsNegPartition s ↔ ∀ j : Fin N₀, s.fPos j + s.tNeg j = 1 := by rw [IsNegPartition]

@[simp, grind =]
lemma isBinaryVariables_iff (s : ConfusionAssignment N₁ N₀ K) :
    IsBinaryVariables s ↔ (∀ k : Fin K, IsBinary (s.x k)) ∧
      (∀ i : Fin N₁, IsBinary (s.tPos i) ∧ IsBinary (s.fNeg i)) ∧
      (∀ j : Fin N₀, IsBinary (s.tNeg j) ∧ IsBinary (s.fPos j)) := by
  rw [IsBinaryVariables]

@[simp, grind =]
lemma isThresholdInRange_iff (s : ConfusionAssignment N₁ N₀ K) :
    IsThresholdInRange s ↔ 0 ≤ s.threshold ∧ s.threshold ≤ (K : ℤ) := by
  rw [IsThresholdInRange]

/-- Literal feasibility predicate for `\eqref{mi1}`–`\eqref{mi11}` as printed in `main.tex`. -/
def IsLiteralIPFeasible (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  IsPosUpperBigM B s ∧ IsPosLowerBigM B s ∧ IsPosPartition s ∧
    IsNegUpperBigM A s ∧ IsLiteralNegLowerBigM A s ∧ IsNegPartition s ∧
    IsBinaryVariables s ∧ IsThresholdInRange s

lemma isLiteralIPFeasible_def (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsLiteralIPFeasible B A s = (IsPosUpperBigM B s ∧ IsPosLowerBigM B s ∧ IsPosPartition s ∧
      IsNegUpperBigM A s ∧ IsLiteralNegLowerBigM A s ∧ IsNegPartition s ∧
      IsBinaryVariables s ∧ IsThresholdInRange s) := by
  rw [IsLiteralIPFeasible]

/-- Repaired feasibility predicate for `\eqref{mi1}`–`\eqref{mi11}` using Big-$M = K + 1$. -/
def IsIPFeasible (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  IsPosUpperBigM B s ∧ IsPosLowerBigM B s ∧ IsPosPartition s ∧
    IsNegUpperBigM A s ∧ IsNegLowerBigM A s ∧ IsNegPartition s ∧
    IsBinaryVariables s ∧ IsThresholdInRange s

lemma isIPFeasible_def (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsIPFeasible B A s = (IsPosUpperBigM B s ∧ IsPosLowerBigM B s ∧ IsPosPartition s ∧
      IsNegUpperBigM A s ∧ IsNegLowerBigM A s ∧ IsNegPartition s ∧
      IsBinaryVariables s ∧ IsThresholdInRange s) := by
  rw [IsIPFeasible]

/-- Canonical confusion-matrix assignment induced by selection vector `x` and threshold `L`. -/
noncomputable def canonicalAssignment
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (x : Fin K → ℝ) (L : ℤ) : ConfusionAssignment N₁ N₀ K where
  x := x
  tPos := fun i ↦ if (L : ℝ) < posVotes B x i then 1 else 0
  fNeg := fun i ↦ if (L : ℝ) < posVotes B x i then 0 else 1
  tNeg := fun j ↦ if negVotes A x j ≤ (L : ℝ) then 1 else 0
  fPos := fun j ↦ if negVotes A x j ≤ (L : ℝ) then 0 else 1
  threshold := L

@[simp] lemma canonicalAssignment_x (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (x : Fin K → ℝ) (L : ℤ) : (canonicalAssignment B A x L).x = x := by
  rw [canonicalAssignment]

@[simp] lemma canonicalAssignment_tPos (B : Matrix (Fin N₁) (Fin K) ℝ)
    (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (L : ℤ) :
    (canonicalAssignment B A x L).tPos =
      fun i ↦ if (L : ℝ) < posVotes B x i then 1 else 0 := by
  rw [canonicalAssignment]

@[simp] lemma canonicalAssignment_fNeg (B : Matrix (Fin N₁) (Fin K) ℝ)
    (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (L : ℤ) :
    (canonicalAssignment B A x L).fNeg =
      fun i ↦ if (L : ℝ) < posVotes B x i then 0 else 1 := by
  rw [canonicalAssignment]

@[simp] lemma canonicalAssignment_tNeg (B : Matrix (Fin N₁) (Fin K) ℝ)
    (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (L : ℤ) :
    (canonicalAssignment B A x L).tNeg =
      fun j ↦ if negVotes A x j ≤ (L : ℝ) then 1 else 0 := by
  rw [canonicalAssignment]

@[simp] lemma canonicalAssignment_fPos (B : Matrix (Fin N₁) (Fin K) ℝ)
    (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (L : ℤ) :
    (canonicalAssignment B A x L).fPos =
      fun j ↦ if negVotes A x j ≤ (L : ℝ) then 0 else 1 := by
  rw [canonicalAssignment]

@[simp] lemma canonicalAssignment_threshold (B : Matrix (Fin N₁) (Fin K) ℝ)
    (A : Matrix (Fin N₀) (Fin K) ℝ) (x : Fin K → ℝ) (L : ℤ) :
    (canonicalAssignment B A x L).threshold = L := by
  rw [canonicalAssignment]

end Constraints

/-- Objective weight quadruple `(wTPos, wFNeg, wTNeg, wFPos)` in `\eqref{miobjective}`. -/
@[ext]
structure ConfusionWeights where
  /-- Weight `W_T^+` on true positives. -/
  wTPos : ℝ
  /-- Weight `W_F^-` on false negatives. -/
  wFNeg : ℝ
  /-- Weight `W_T^-` on true negatives. -/
  wTNeg : ℝ
  /-- Weight `W_F^+` on false positives. -/
  wFPos : ℝ

/-- Evaluate a `ConfusionAssignment` under weight configuration `w`. -/
def ConfusionAssignment.evalWeights {N₁ N₀ K : ℕ}
    (s : ConfusionAssignment N₁ N₀ K) (w : ConfusionWeights) : ℝ :=
  s.weightedObj w.wTPos w.wFNeg w.wTNeg w.wFPos

lemma ConfusionAssignment.evalWeights_def {N₁ N₀ K : ℕ}
    (s : ConfusionAssignment N₁ N₀ K) (w : ConfusionWeights) :
    s.evalWeights w = s.weightedObj w.wTPos w.wFNeg w.wTNeg w.wFPos := by
  rw [evalWeights]

end Papers.arxiv_2205_01088
