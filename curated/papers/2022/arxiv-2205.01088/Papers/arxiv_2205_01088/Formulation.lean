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
public import Papers.arxiv_2205_01088.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Programming Formulation for Binary Ensemble Pruning

Formalizes Section 3 and Table 1 of Bastos,
de Oliveira, and Valle, *"Ensemble pruning via an integer programming approach with diversity
constraints"* (`arXiv:2205.01088v1`), including vote counts, confusion-matrix counts, the Table 1
bridge to `ProbabilityTheory.ConfusionMatrix`, and Big-$M$ threshold characterizations via
`Optimization.SatisfiesLowerBigM`.
-/

public section

namespace Papers.arxiv_2205_01088

open Optimization ProbabilityTheory

/-! ### Selected classifier counts and vote totals -/

section MatricesAndVotes

/-- Selected classifier count vanishes on the zero selection vector. -/
@[simp]
theorem selectedCount_zero (K : ℕ) : selectedCount (0 : Fin K → ℝ) = 0 := by
  simp [selectedCount_def]

/-- Selected classifier count equals `K` on the all-ones selection vector. -/
@[simp]
theorem selectedCount_one (K : ℕ) : selectedCount (1 : Fin K → ℝ) = (K : ℝ) := by
  simp [selectedCount_def]

/-- Nonnegativity of `selectedCount` for nonnegative selection variables. -/
theorem selectedCount_nonneg {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) :
    0 ≤ selectedCount x := by
  rw [selectedCount_def]
  exact Finset.sum_nonneg fun k _ ↦ hx k

/-- Upper bound `selectedCount x ≤ K` when each selection variable is at most `1`. -/
theorem selectedCount_le {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, x k ≤ 1) :
    selectedCount x ≤ (K : ℝ) := by
  rw [selectedCount_def]
  calc
    ∑ k : Fin K, x k ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hx k
    _ = (K : ℝ) := by simp

/-- The sum of a `{0, 1}`-valued function over a finite type equals the cardinality of its
unit-value fiber. -/
theorem sum_binary_eq_card_filter {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, IsBinary (f i)) :
    (∑ i : ι, f i) = ((Finset.univ.filter fun i ↦ f i = 1).card : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ f i = 1)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ f i = 1), f i) =
      ((Finset.univ.filter fun i ↦ f i = 1).card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]
    simp
  have h0 : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ f i = 1), f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hf i).eq_zero_of_ne_one (Finset.mem_filter.mp hi).2
  rw [h1, h0, add_zero]

/-- For a binary selection vector `x`, `selectedCount x` equals `(selectedSet x).card`. -/
theorem selectedCount_eq_card {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k)) :
    selectedCount x = ((selectedSet x).card : ℝ) := by
  classical
  rw [selectedCount_def, sum_binary_eq_card_filter hx]
  congr 2
  ext k
  simp

/-- For a binary selection vector `x`, `selectedCount x` equals a natural number `S ≤ K`. -/
theorem exists_nat_selectedCount {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k)) :
    ∃ S : ℕ, S ≤ K ∧ selectedCount x = (S : ℝ) :=
  ⟨(selectedSet x).card, (Finset.card_le_univ _).trans_eq (Fintype.card_fin K),
    selectedCount_eq_card hx⟩

private lemma sum_mul_eq_sum_selectedSet {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k))
    (w : Fin K → ℝ) :
    (∑ k : Fin K, x k * w k) = ∑ k ∈ selectedSet x, w k := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ x k = 1)]
  have h0 : (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ x k = 1), x k * w k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [(hx k).eq_zero_of_ne_one (Finset.mem_filter.mp hk).2, zero_mul]
  have hset : Finset.univ.filter (fun k ↦ x k = 1) = selectedSet x := by ext k; simp
  rw [h0, add_zero, hset]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(mem_selectedSet_iff x k).mp hk, one_mul]

/-- Nonnegativity of positive-sample vote counts for binary `B` and `x`. -/
theorem posVotes_nonneg {N₁ K : ℕ} {B : Matrix (Fin N₁) (Fin K) ℝ} {x : Fin K → ℝ}
    (hB : IsBinaryMatrix B) (hx : ∀ k, IsBinary (x k)) (i : Fin N₁) :
    0 ≤ posVotes B x i := by
  rw [isBinaryMatrix_iff] at hB
  rw [posVotes_def]
  exact Finset.sum_nonneg fun k _ ↦ ((hx k).mul (hB i k)).nonneg

/-- Positive-sample vote count is bounded above by `selectedCount x`. -/
theorem posVotes_le_selectedCount {N₁ K : ℕ} {B : Matrix (Fin N₁) (Fin K) ℝ} {x : Fin K → ℝ}
    (hB : IsBinaryMatrix B) (hx : ∀ k, IsBinary (x k)) (i : Fin N₁) :
    posVotes B x i ≤ selectedCount x := by
  rw [isBinaryMatrix_iff] at hB
  rw [posVotes_def, selectedCount_def]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hx k).nonneg (hB i k).le_one

/-- Positive-sample vote count is bounded above by `K`. -/
theorem posVotes_le_card {N₁ K : ℕ} {B : Matrix (Fin N₁) (Fin K) ℝ} {x : Fin K → ℝ}
    (hB : IsBinaryMatrix B) (hx : ∀ k, IsBinary (x k)) (i : Fin N₁) :
    posVotes B x i ≤ (K : ℝ) :=
  (posVotes_le_selectedCount hB hx i).trans (selectedCount_le fun k ↦ (hx k).le_one)

/-- For binary `B` and `x`, `posVotes B x i` equals a natural number `m ≤ K`. -/
theorem exists_nat_posVotes {N₁ K : ℕ} {B : Matrix (Fin N₁) (Fin K) ℝ} {x : Fin K → ℝ}
    (hB : IsBinaryMatrix B) (hx : ∀ k, IsBinary (x k)) (i : Fin N₁) :
    ∃ m : ℕ, m ≤ K ∧ posVotes B x i = (m : ℝ) := by
  classical
  rw [isBinaryMatrix_iff] at hB
  refine ⟨(Finset.univ.filter fun k ↦ x k * B i k = 1).card,
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K), ?_⟩
  rw [posVotes_def, sum_binary_eq_card_filter fun k ↦ (hx k).mul (hB i k)]

/-- For binary `x`, `posVotes B x i` equals the sum of `B i k` over `k ∈ selectedSet x`. -/
theorem posVotes_eq_sum_selectedSet {N₁ K : ℕ} (B : Matrix (Fin N₁) (Fin K) ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k)) (i : Fin N₁) :
    posVotes B x i = ∑ k ∈ selectedSet x, B i k := by
  rw [posVotes_def]
  exact sum_mul_eq_sum_selectedSet hx (fun k ↦ B i k)

/-- Nonnegativity of negative-sample positive-vote counts for binary `A` and `x`. -/
theorem negVotes_nonneg {N₀ K : ℕ} {A : Matrix (Fin N₀) (Fin K) ℝ} {x : Fin K → ℝ}
    (hA : IsBinaryMatrix A) (hx : ∀ k, IsBinary (x k)) (j : Fin N₀) :
    0 ≤ negVotes A x j := by
  rw [isBinaryMatrix_iff] at hA
  rw [negVotes_def]
  exact Finset.sum_nonneg fun k _ ↦ ((hx k).mul (hA j k)).nonneg

/-- Negative-sample positive-vote count is bounded above by `selectedCount x`. -/
theorem negVotes_le_selectedCount {N₀ K : ℕ} {A : Matrix (Fin N₀) (Fin K) ℝ} {x : Fin K → ℝ}
    (hA : IsBinaryMatrix A) (hx : ∀ k, IsBinary (x k)) (j : Fin N₀) :
    negVotes A x j ≤ selectedCount x := by
  rw [isBinaryMatrix_iff] at hA
  rw [negVotes_def, selectedCount_def]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hx k).nonneg (hA j k).le_one

/-- Negative-sample positive-vote count is bounded above by `K`. -/
theorem negVotes_le_card {N₀ K : ℕ} {A : Matrix (Fin N₀) (Fin K) ℝ} {x : Fin K → ℝ}
    (hA : IsBinaryMatrix A) (hx : ∀ k, IsBinary (x k)) (j : Fin N₀) :
    negVotes A x j ≤ (K : ℝ) :=
  (negVotes_le_selectedCount hA hx j).trans (selectedCount_le fun k ↦ (hx k).le_one)

/-- For binary `A` and `x`, `negVotes A x j` equals a natural number `m ≤ K`. -/
theorem exists_nat_negVotes {N₀ K : ℕ} {A : Matrix (Fin N₀) (Fin K) ℝ} {x : Fin K → ℝ}
    (hA : IsBinaryMatrix A) (hx : ∀ k, IsBinary (x k)) (j : Fin N₀) :
    ∃ m : ℕ, m ≤ K ∧ negVotes A x j = (m : ℝ) := by
  classical
  rw [isBinaryMatrix_iff] at hA
  refine ⟨(Finset.univ.filter fun k ↦ x k * A j k = 1).card,
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K), ?_⟩
  rw [negVotes_def, sum_binary_eq_card_filter fun k ↦ (hx k).mul (hA j k)]

/-- For binary `x`, `negVotes A x j` equals the sum of `A j k` over `k ∈ selectedSet x`. -/
theorem negVotes_eq_sum_selectedSet {N₀ K : ℕ} (A : Matrix (Fin N₀) (Fin K) ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k)) (j : Fin N₀) :
    negVotes A x j = ∑ k ∈ selectedSet x, A j k := by
  rw [negVotes_def]
  exact sum_mul_eq_sum_selectedSet hx (fun k ↦ A j k)

end MatricesAndVotes

/-! ### Boolean dataset labels and ensemble predictions -/

section DatasetAndPredictions

/-- Ground-truth class labels on `N₁` positive samples followed by `N₀` negative samples. -/
def datasetTruth (N₁ N₀ : ℕ) (p : Fin (N₁ + N₀)) : Bool :=
  Fin.addCases (fun _ ↦ true) (fun _ ↦ false) p

/-- Unfolding lemma for `datasetTruth`. -/
lemma datasetTruth_def (N₁ N₀ : ℕ) :
    datasetTruth N₁ N₀ = Fin.addCases (fun _ ↦ true) (fun _ ↦ false) := by
  funext p; rw [datasetTruth]

/-- Evaluation of `datasetTruth` on positive sample `Fin.castAdd N₀ i`. -/
@[simp]
lemma datasetTruth_castAdd (N₁ N₀ : ℕ) (i : Fin N₁) :
    datasetTruth N₁ N₀ (Fin.castAdd N₀ i) = true := by
  rw [datasetTruth_def]; simp

/-- Evaluation of `datasetTruth` on negative sample `Fin.natAdd N₁ j`. -/
@[simp]
lemma datasetTruth_natAdd (N₁ N₀ : ℕ) (j : Fin N₀) :
    datasetTruth N₁ N₀ (Fin.natAdd N₁ j) = false := by
  rw [datasetTruth_def]; simp

/-- Binary prediction of individual classifier `k` across all `N₁ + N₀` samples induced by
positive-class matrix `B` and negative-class matrix `A` (`1` = predicted positive). -/
noncomputable def classifierPredict {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k : Fin K) (p : Fin (N₁ + N₀)) : Bool :=
  Fin.addCases (fun i ↦ decide (B i k = 1)) (fun j ↦ decide (A j k = 1)) p

/-- Unfolding lemma for `classifierPredict`. -/
lemma classifierPredict_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ) (k : Fin K) :
    classifierPredict B A k =
      Fin.addCases (fun i ↦ decide (B i k = 1)) (fun j ↦ decide (A j k = 1)) := by
  funext p; rw [classifierPredict]

/-- Evaluation of `classifierPredict` on positive sample `Fin.castAdd N₀ i`. -/
@[simp]
lemma classifierPredict_castAdd {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k : Fin K) (i : Fin N₁) :
    classifierPredict B A k (Fin.castAdd N₀ i) = decide (B i k = 1) := by
  rw [classifierPredict_def]; simp

/-- Evaluation of `classifierPredict` on negative sample `Fin.natAdd N₁ j`. -/
@[simp]
lemma classifierPredict_natAdd {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k : Fin K) (j : Fin N₀) :
    classifierPredict B A k (Fin.natAdd N₁ j) = decide (A j k = 1) := by
  rw [classifierPredict_def]; simp

/-- Ensemble threshold prediction rule `Fin (N₁ + N₀) → Bool` for selection vector `x` and
integer threshold `L`: predicts `true` iff positive votes strictly exceed `L`. -/
noncomputable def ensemblePredict {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (x : Fin K → ℝ) (L : ℤ) (p : Fin (N₁ + N₀)) : Bool :=
  Fin.addCases (fun i ↦ decide ((L : ℝ) < posVotes B x i))
    (fun j ↦ decide ((L : ℝ) < negVotes A x j)) p

/-- Unfolding lemma for `ensemblePredict`. -/
lemma ensemblePredict_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (x : Fin K → ℝ) (L : ℤ) :
    ensemblePredict B A x L =
      Fin.addCases (fun i ↦ decide ((L : ℝ) < posVotes B x i))
        (fun j ↦ decide ((L : ℝ) < negVotes A x j)) := by
  funext p; rw [ensemblePredict]

/-- Evaluation of `ensemblePredict` on positive sample `Fin.castAdd N₀ i`. -/
@[simp]
lemma ensemblePredict_castAdd {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (x : Fin K → ℝ) (L : ℤ) (i : Fin N₁) :
    ensemblePredict B A x L (Fin.castAdd N₀ i) = decide ((L : ℝ) < posVotes B x i) := by
  rw [ensemblePredict_def]; simp

/-- Evaluation of `ensemblePredict` on negative sample `Fin.natAdd N₁ j`. -/
@[simp]
lemma ensemblePredict_natAdd {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (x : Fin K → ℝ) (L : ℤ) (j : Fin N₀) :
    ensemblePredict B A x L (Fin.natAdd N₁ j) = decide ((L : ℝ) < negVotes A x j) := by
  rw [ensemblePredict_def]; simp

end DatasetAndPredictions

/-! ### Confusion-matrix conversion and weighted objective -/

section AssignmentAndConfusionMatrix

namespace ConfusionAssignment

variable {N₁ N₀ K : ℕ}

/-- Expresses `weightedObj` directly in terms of `T⁺`, `F⁻`, `T⁻`, `F⁺`. -/
theorem weightedObj_eq_counts (s : ConfusionAssignment N₁ N₀ K)
    (wTPos wFNeg wTNeg wFPos : ℝ) :
    s.weightedObj wTPos wFNeg wTNeg wFPos =
      wTPos * s.truePositives + wFNeg * s.falseNegatives +
        wTNeg * s.trueNegatives + wFPos * s.falsePositives := by
  simp only [weightedObj_def, truePositives_def, falseNegatives_def, trueNegatives_def,
    falsePositives_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Empirical `ProbabilityTheory.ConfusionMatrix` induced by the `0`/`1` indicator variables
`(tPos, fNeg, fPos, tNeg)` of a `ConfusionAssignment`. -/
noncomputable def toConfusionMatrix (s : ConfusionAssignment N₁ N₀ K) : ConfusionMatrix where
  tp := (Finset.univ.filter fun i : Fin N₁ ↦ s.tPos i = 1).card
  fn := (Finset.univ.filter fun i : Fin N₁ ↦ s.fNeg i = 1).card
  fp := (Finset.univ.filter fun j : Fin N₀ ↦ s.fPos j = 1).card
  tn := (Finset.univ.filter fun j : Fin N₀ ↦ s.tNeg j = 1).card

/-- Unfolding lemma for `ConfusionAssignment.toConfusionMatrix`. -/
lemma toConfusionMatrix_def (s : ConfusionAssignment N₁ N₀ K) :
    s.toConfusionMatrix =
      { tp := (Finset.univ.filter fun i : Fin N₁ ↦ s.tPos i = 1).card
        fn := (Finset.univ.filter fun i : Fin N₁ ↦ s.fNeg i = 1).card
        fp := (Finset.univ.filter fun j : Fin N₀ ↦ s.fPos j = 1).card
        tn := (Finset.univ.filter fun j : Fin N₀ ↦ s.tNeg j = 1).card } := by
  rw [toConfusionMatrix]

/-- True positive count of `s.toConfusionMatrix`. -/
@[simp]
lemma toConfusionMatrix_tp (s : ConfusionAssignment N₁ N₀ K) :
    s.toConfusionMatrix.tp = (Finset.univ.filter fun i : Fin N₁ ↦ s.tPos i = 1).card := by
  rw [toConfusionMatrix_def]

/-- False negative count of `s.toConfusionMatrix`. -/
@[simp]
lemma toConfusionMatrix_fn (s : ConfusionAssignment N₁ N₀ K) :
    s.toConfusionMatrix.fn = (Finset.univ.filter fun i : Fin N₁ ↦ s.fNeg i = 1).card := by
  rw [toConfusionMatrix_def]

/-- False positive count of `s.toConfusionMatrix`. -/
@[simp]
lemma toConfusionMatrix_fp (s : ConfusionAssignment N₁ N₀ K) :
    s.toConfusionMatrix.fp = (Finset.univ.filter fun j : Fin N₀ ↦ s.fPos j = 1).card := by
  rw [toConfusionMatrix_def]

/-- True negative count of `s.toConfusionMatrix`. -/
@[simp]
lemma toConfusionMatrix_tn (s : ConfusionAssignment N₁ N₀ K) :
    s.toConfusionMatrix.tn = (Finset.univ.filter fun j : Fin N₀ ↦ s.tNeg j = 1).card := by
  rw [toConfusionMatrix_def]

/-- Under `IsBinaryVariables s`, `(s.toConfusionMatrix.tp : ℝ)` equals `s.truePositives`. -/
theorem toConfusionMatrix_tp_cast {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) :
    (s.toConfusionMatrix.tp : ℝ) = s.truePositives := by
  rw [isBinaryVariables_iff] at hBin
  rw [toConfusionMatrix_tp, truePositives_def,
    ← sum_binary_eq_card_filter fun i ↦ (hBin.2.1 i).1]

/-- Under `IsBinaryVariables s`, `(s.toConfusionMatrix.fn : ℝ)` equals `s.falseNegatives`. -/
theorem toConfusionMatrix_fn_cast {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) :
    (s.toConfusionMatrix.fn : ℝ) = s.falseNegatives := by
  rw [isBinaryVariables_iff] at hBin
  rw [toConfusionMatrix_fn, falseNegatives_def,
    ← sum_binary_eq_card_filter fun i ↦ (hBin.2.1 i).2]

/-- Under `IsBinaryVariables s`, `(s.toConfusionMatrix.fp : ℝ)` equals `s.falsePositives`. -/
theorem toConfusionMatrix_fp_cast {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) :
    (s.toConfusionMatrix.fp : ℝ) = s.falsePositives := by
  rw [isBinaryVariables_iff] at hBin
  rw [toConfusionMatrix_fp, falsePositives_def,
    ← sum_binary_eq_card_filter fun j ↦ (hBin.2.2 j).2]

/-- Under `IsBinaryVariables s`, `(s.toConfusionMatrix.tn : ℝ)` equals `s.trueNegatives`. -/
theorem toConfusionMatrix_tn_cast {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) :
    (s.toConfusionMatrix.tn : ℝ) = s.trueNegatives := by
  rw [isBinaryVariables_iff] at hBin
  rw [toConfusionMatrix_tn, trueNegatives_def,
    ← sum_binary_eq_card_filter fun j ↦ (hBin.2.2 j).1]

private lemma card_filter_eq_add_card_filter_eq_of_partition {M : ℕ} {f g : Fin M → ℝ}
    (hf : ∀ i, IsBinary (f i)) (hpart : ∀ i, f i + g i = 1) :
    (Finset.univ.filter fun i ↦ f i = 1).card +
      (Finset.univ.filter fun i ↦ g i = 1).card = M := by
  classical
  have hg : (Finset.univ.filter fun i ↦ g i = 1) =
      Finset.univ.filter fun i ↦ ¬ (f i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hf i with h0 | h1 <;> have hp := hpart i <;>
      constructor <;> intro h <;> first | exact absurd h1 h | linarith
  rw [hg, Finset.univ.card_filter_add_card_filter_not (fun i ↦ f i = 1),
    Finset.card_univ, Fintype.card_fin]

/-- Under binary variables and positive-class partition `\eqref{mi3}`,
`s.toConfusionMatrix.posTotal = N₁`. -/
theorem toConfusionMatrix_posTotal {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) (hPart : IsPosPartition s) :
    s.toConfusionMatrix.posTotal = N₁ := by
  rw [isBinaryVariables_iff] at hBin
  rw [isPosPartition_iff] at hPart
  rw [ConfusionMatrix.posTotal_def, toConfusionMatrix_tp, toConfusionMatrix_fn]
  exact card_filter_eq_add_card_filter_eq_of_partition (fun i ↦ (hBin.2.1 i).1) hPart

/-- Under binary variables and negative-class partition `\eqref{mi6}`,
`s.toConfusionMatrix.negTotal = N₀`. -/
theorem toConfusionMatrix_negTotal {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) (hPart : IsNegPartition s) :
    s.toConfusionMatrix.negTotal = N₀ := by
  rw [isBinaryVariables_iff] at hBin
  rw [isNegPartition_iff] at hPart
  rw [ConfusionMatrix.negTotal_def, toConfusionMatrix_fp, toConfusionMatrix_tn]
  exact card_filter_eq_add_card_filter_eq_of_partition (fun j ↦ (hBin.2.2 j).2) hPart

/-- Under binary variables and both partition constraints, `s.toConfusionMatrix.total = N₁ + N₀`. -/
theorem toConfusionMatrix_total {s : ConfusionAssignment N₁ N₀ K}
    (hBin : IsBinaryVariables s) (hPos : IsPosPartition s) (hNeg : IsNegPartition s) :
    s.toConfusionMatrix.total = N₁ + N₀ := by
  rw [ConfusionMatrix.total_eq_posTotal_add_negTotal,
    toConfusionMatrix_posTotal hBin hPos, toConfusionMatrix_negTotal hBin hNeg]

end ConfusionAssignment

end AssignmentAndConfusionMatrix

/-! ### Big-$M$ threshold constraints and exact characterizations -/

section Constraints

variable {N₁ N₀ K : ℕ}

/-- Bridge between the positive-sample Big-$M$ pair `\eqref{mi1}`–`\eqref{mi2}` and
`Optimization.SatisfiesLowerBigM` with `a = L + 1`, `t = posVotes B s.x i`, `ε = 1`, and
`M₁ = M₂ = K + 1`. -/
theorem isPosUpperBigM_and_isPosLowerBigM_iff_satisfiesLowerBigM
    (B : Matrix (Fin N₁) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) :
    (IsPosUpperBigM B s ∧ IsPosLowerBigM B s) ↔
      ∀ i : Fin N₁, SatisfiesLowerBigM ((s.threshold : ℝ) + 1) (posVotes B s.x i)
        1 ((K : ℝ) + 1) ((K : ℝ) + 1) (s.tPos i) := by
  simp only [isPosUpperBigM_iff, isPosLowerBigM_iff, satisfiesLowerBigM_iff, ← forall_and]
  refine forall_congr' fun _ ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Bridge between the negative-sample Big-$M$ pair `\eqref{mi4}` and repaired `\eqref{mi5}` and
`Optimization.SatisfiesLowerBigM` with `a = negVotes A s.x j`, `t = L`, `ε = 1`, `M₁ = K + 1`,
and `M₂ = K`. -/
theorem isNegUpperBigM_and_isNegLowerBigM_iff_satisfiesLowerBigM
    (A : Matrix (Fin N₀) (Fin K) ℝ) (s : ConfusionAssignment N₁ N₀ K) :
    (IsNegUpperBigM A s ∧ IsNegLowerBigM A s) ↔
      ∀ j : Fin N₀, SatisfiesLowerBigM (negVotes A s.x j) (s.threshold : ℝ)
        1 ((K : ℝ) + 1) (K : ℝ) (s.tNeg j) := by
  simp only [isNegUpperBigM_iff, isNegLowerBigM_iff, satisfiesLowerBigM_iff, ← forall_and]
  refine forall_congr' fun _ ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma int_lt_natCast_iff_add_one_le {L : ℤ} {m : ℕ} :
    (L : ℝ) < (m : ℝ) ↔ (L : ℝ) + 1 ≤ (m : ℝ) := by
  have h1 : (L : ℝ) < (m : ℝ) ↔ L < (m : ℤ) := by exact_mod_cast Iff.rfl
  have h2 : (L : ℝ) + 1 ≤ (m : ℝ) ↔ L + 1 ≤ (m : ℤ) := by exact_mod_cast Iff.rfl
  rw [h1, h2]
  omega

private lemma natCast_le_intCast_of_lt_add_one {m : ℕ} {L : ℤ}
    (h : (m : ℝ) < (L : ℝ) + 1) : (m : ℝ) ≤ (L : ℝ) := by
  have h1 : (m : ℤ) < L + 1 := by exact_mod_cast h
  exact_mod_cast (by omega : (m : ℤ) ≤ L)

private lemma posBigM_pair_iff {K : ℕ} {L : ℤ} {v t : ℝ}
    (hv0 : 0 ≤ v) (hvK : v ≤ (K : ℝ)) (hvInt : ∃ m : ℕ, v = (m : ℝ))
    (hL0 : 0 ≤ L) (hLK : L ≤ (K : ℤ)) (ht : IsBinary t) :
    (((L : ℝ) + 1 - v ≤ ((K : ℝ) + 1) * (1 - t)) ∧
      (v - (L : ℝ) ≤ ((K : ℝ) + 1) * t)) ↔ (t = 1 ↔ (L : ℝ) < v) := by
  obtain ⟨m, rfl⟩ := hvInt
  have hL0R : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL0
  have hLKR : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLK
  rw [int_lt_natCast_iff_add_one_le]
  constructor
  · intro ⟨h1, h2⟩
    exact ((satisfiesLowerBigM_iff ((L : ℝ) + 1) (m : ℝ) 1 ((K : ℝ) + 1) ((K : ℝ) + 1) t).mpr
      ⟨by linarith, by linarith⟩).eq_one_iff_le_of_pos zero_lt_one ht
  · intro hiff
    rcases ht with rfl | rfl
    · have hnot : ¬ ((L : ℝ) + 1 ≤ (m : ℝ)) := fun hle ↦ by
        have h01 : (0 : ℝ) = 1 := hiff.mpr hle
        norm_num at h01
      have hle := natCast_le_intCast_of_lt_add_one (not_le.mp hnot)
      exact ⟨by linarith, by linarith⟩
    · have hle := hiff.mp rfl
      exact ⟨by linarith, by linarith⟩

private lemma negBigM_pair_iff {K : ℕ} {L : ℤ} {v t : ℝ}
    (hv0 : 0 ≤ v) (hvK : v ≤ (K : ℝ)) (hvInt : ∃ m : ℕ, v = (m : ℝ))
    (hL0 : 0 ≤ L) (hLK : L ≤ (K : ℤ)) (ht : IsBinary t) :
    ((v - (L : ℝ) ≤ (K : ℝ) * (1 - t)) ∧
      ((L : ℝ) + 1 - v ≤ ((K : ℝ) + 1) * t)) ↔ (t = 1 ↔ v ≤ (L : ℝ)) := by
  obtain ⟨m, rfl⟩ := hvInt
  have hL0R : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL0
  have hLKR : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLK
  constructor
  · intro ⟨h1, h2⟩
    exact ((satisfiesLowerBigM_iff (m : ℝ) (L : ℝ) 1 ((K : ℝ) + 1) (K : ℝ) t).mpr
      ⟨by linarith, by linarith⟩).eq_one_iff_le_of_pos zero_lt_one ht
  · intro hiff
    rcases ht with rfl | rfl
    · have hnot : ¬ ((m : ℝ) ≤ (L : ℝ)) := fun hle ↦ by
        have h01 : (0 : ℝ) = 1 := hiff.mpr hle
        norm_num at h01
      have hle := int_lt_natCast_iff_add_one_le.mp (not_le.mp hnot)
      exact ⟨by linarith, by linarith⟩
    · have hle := hiff.mp rfl
      exact ⟨by linarith, by linarith⟩

/-- Exact threshold characterization of `IsIPFeasible` for binary prediction matrices `B, A`. -/
theorem isIPFeasible_iff_threshold
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsIPFeasible B A s ↔
      (∀ k : Fin K, IsBinary (s.x k)) ∧
        (0 ≤ s.threshold ∧ s.threshold ≤ (K : ℤ)) ∧
        (∀ i : Fin N₁,
          (s.tPos i = 1 ↔ (s.threshold : ℝ) < posVotes B s.x i) ∧
            IsBinary (s.tPos i) ∧ s.fNeg i = 1 - s.tPos i) ∧
        (∀ j : Fin N₀,
          (s.tNeg j = 1 ↔ negVotes A s.x j ≤ (s.threshold : ℝ)) ∧
            IsBinary (s.tNeg j) ∧ s.fPos j = 1 - s.tNeg j) := by
  rw [isIPFeasible_def, isPosUpperBigM_iff, isPosLowerBigM_iff, isPosPartition_iff,
    isNegUpperBigM_iff, isNegLowerBigM_iff, isNegPartition_iff,
    isBinaryVariables_iff, isThresholdInRange_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨hx, hPosBin, hNegBin⟩, hL0, hLK⟩
    refine ⟨hx, ⟨hL0, hLK⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨m, _, hm⟩ := exists_nat_posVotes hB hx i
      have hiff := (posBigM_pair_iff (posVotes_nonneg hB hx i) (posVotes_le_card hB hx i)
        ⟨m, hm⟩ hL0 hLK (hPosBin i).1).mp ⟨h1 i, h2 i⟩
      exact ⟨hiff, (hPosBin i).1, by linarith [h3 i]⟩
    · obtain ⟨m, _, hm⟩ := exists_nat_negVotes hA hx j
      have hiff := (negBigM_pair_iff (negVotes_nonneg hA hx j) (negVotes_le_card hA hx j)
        ⟨m, hm⟩ hL0 hLK (hNegBin j).1).mp ⟨h4 j, h5 j⟩
      exact ⟨hiff, (hNegBin j).1, by linarith [h6 j]⟩
  · rintro ⟨hx, ⟨hL0, hLK⟩, hPos, hNeg⟩
    have hPosPair : ∀ i,
        (((s.threshold : ℝ) + 1 - posVotes B s.x i ≤ ((K : ℝ) + 1) * (1 - s.tPos i)) ∧
          (posVotes B s.x i - (s.threshold : ℝ) ≤ ((K : ℝ) + 1) * s.tPos i)) := by
      intro i
      obtain ⟨m, _, hm⟩ := exists_nat_posVotes hB hx i
      exact (posBigM_pair_iff (posVotes_nonneg hB hx i) (posVotes_le_card hB hx i)
        ⟨m, hm⟩ hL0 hLK (hPos i).2.1).mpr (hPos i).1
    have hNegPair : ∀ j,
        ((negVotes A s.x j - (s.threshold : ℝ) ≤ (K : ℝ) * (1 - s.tNeg j)) ∧
          (((s.threshold : ℝ) + 1 - negVotes A s.x j ≤ ((K : ℝ) + 1) * s.tNeg j))) := by
      intro j
      obtain ⟨m, _, hm⟩ := exists_nat_negVotes hA hx j
      exact (negBigM_pair_iff (negVotes_nonneg hA hx j) (negVotes_le_card hA hx j)
        ⟨m, hm⟩ hL0 hLK (hNeg j).2.1).mpr (hNeg j).1
    refine ⟨fun i ↦ (hPosPair i).1, fun i ↦ (hPosPair i).2, fun i ↦ ?_,
      fun j ↦ (hNegPair j).1, fun j ↦ (hNegPair j).2, fun j ↦ ?_,
      ⟨hx, fun i ↦ ⟨(hPos i).2.1, ?_⟩, fun j ↦ ⟨(hNeg j).2.1, ?_⟩⟩, hL0, hLK⟩
    · rw [(hPos i).2.2]; ring
    · rw [(hNeg j).2.2]; ring
    · rw [(hPos i).2.2]; exact (hPos i).2.1.one_sub
    · rw [(hNeg j).2.2]; exact (hNeg j).2.1.one_sub

/-- Exact characterization of the literal printed IP feasibility predicate `IsLiteralIPFeasible`:
it holds iff `IsIPFeasible B A s` holds and, whenever `s.threshold = K`, every negative sample
receives at least one positive vote (`1 ≤ negVotes A s.x j`). -/
theorem isLiteralIPFeasible_iff
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hA : IsBinaryMatrix A) (s : ConfusionAssignment N₁ N₀ K) :
    IsLiteralIPFeasible B A s ↔
      IsIPFeasible B A s ∧
        (s.threshold = (K : ℤ) → ∀ j : Fin N₀, 1 ≤ negVotes A s.x j) := by
  rw [isLiteralIPFeasible_def, isIPFeasible_def, isLiteralNegLowerBigM_iff,
    isNegLowerBigM_iff, isBinaryVariables_iff, isThresholdInRange_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, hBin, hL⟩
    refine ⟨⟨h1, h2, h3, h4, fun j ↦ ?_, h6, hBin, hL⟩, fun hEq j ↦ ?_⟩
    · have h5j := h5 j
      have ht0 : 0 ≤ s.tNeg j := (hBin.2.2 j).1.nonneg
      linarith
    · have h5j := h5 j
      rw [hEq] at h5j
      push_cast at h5j
      rcases (hBin.2.2 j).1 with ht | ht
      · rw [ht, mul_zero] at h5j
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        linarith
      · rw [ht, mul_one] at h5j
        linarith
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, hBin, hL⟩, hEdge⟩
    refine ⟨h1, h2, h3, h4, fun j ↦ ?_, h6, hBin, hL⟩
    rcases (hBin.2.2 j).1 with ht | ht
    · have h5j := h5 j
      rw [ht, mul_zero] at h5j ⊢
      exact h5j
    · rw [ht, mul_one]
      rcases lt_or_eq_of_le hL.2 with hLt | hEq
      · have hLtR : (s.threshold : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast (by omega : s.threshold + 1 ≤ K)
        have hv0 := negVotes_nonneg hA hBin.1 j
        linarith
      · have hv := hEdge hEq j
        rw [hEq]
        push_cast
        linarith

/-- Every literal IP-feasible assignment satisfies the repaired predicate `IsIPFeasible`. -/
theorem isIPFeasible_of_isLiteralIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsLiteralIPFeasible B A s) :
    IsIPFeasible B A s := by
  rw [isLiteralIPFeasible_def, isLiteralNegLowerBigM_iff, isBinaryVariables_iff] at hs
  rw [isIPFeasible_def, isNegLowerBigM_iff, isBinaryVariables_iff]
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, hBin, hL⟩
  refine ⟨h1, h2, h3, h4, fun j ↦ ?_, h6, hBin, hL⟩
  have h5j := h5 j
  have ht0 : 0 ≤ s.tNeg j := (hBin.2.2 j).1.nonneg
  linarith

/-- Whenever `s.threshold < K`, `IsLiteralIPFeasible` and `IsIPFeasible` are equivalent. -/
theorem isLiteralIPFeasible_iff_isIPFeasible_of_lt
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hA : IsBinaryMatrix A) {s : ConfusionAssignment N₁ N₀ K} (hLt : s.threshold < (K : ℤ)) :
    IsLiteralIPFeasible B A s ↔ IsIPFeasible B A s := by
  rw [isLiteralIPFeasible_iff hA]
  exact and_iff_left fun hEq ↦ absurd hEq (ne_of_lt hLt)

/-- Whenever `s.threshold ≤ selectedCount s.x - 1`, `IsLiteralIPFeasible` agrees with
`IsIPFeasible`. -/
theorem isLiteralIPFeasible_iff_isIPFeasible_of_le_selectedCount_sub_one
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hA : IsBinaryMatrix A) {s : ConfusionAssignment N₁ N₀ K}
    (hx : ∀ k, IsBinary (s.x k))
    (hLS : (s.threshold : ℝ) ≤ selectedCount s.x - 1) :
    IsLiteralIPFeasible B A s ↔ IsIPFeasible B A s := by
  have hS : selectedCount s.x ≤ (K : ℝ) := selectedCount_le fun k ↦ (hx k).le_one
  have hLtR : (s.threshold : ℝ) < (K : ℝ) := by linarith
  exact isLiteralIPFeasible_iff_isIPFeasible_of_lt hA (by exact_mod_cast hLtR)

/-- The canonical assignment satisfies `IsIPFeasible` whenever `B, A` are binary matrices,
`x` is binary, and `0 ≤ L ≤ K`. -/
theorem isIPFeasible_canonicalAssignment
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k))
    {L : ℤ} (hL0 : 0 ≤ L) (hLK : L ≤ (K : ℤ)) :
    IsIPFeasible B A (canonicalAssignment B A x L) := by
  rw [isIPFeasible_iff_threshold hB hA]
  simp only [canonicalAssignment_x, canonicalAssignment_threshold, canonicalAssignment_tPos,
    canonicalAssignment_fNeg, canonicalAssignment_tNeg, canonicalAssignment_fPos]
  refine ⟨hx, ⟨hL0, hLK⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · split_ifs with h
    · exact ⟨by simp [h], isBinary_one, by norm_num⟩
    · exact ⟨by simp [h], isBinary_zero, by norm_num⟩
  · split_ifs with h
    · exact ⟨by simp [h], isBinary_one, by norm_num⟩
    · exact ⟨by simp [h], isBinary_zero, by norm_num⟩

/-- The canonical assignment satisfies `IsLiteralIPFeasible` whenever `0 ≤ L < K`. -/
theorem isLiteralIPFeasible_canonicalAssignment_of_lt
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k))
    {L : ℤ} (hL0 : 0 ≤ L) (hLt : L < (K : ℤ)) :
    IsLiteralIPFeasible B A (canonicalAssignment B A x L) := by
  have hLt' : (canonicalAssignment B A x L).threshold < (K : ℤ) := by
    rw [canonicalAssignment_threshold]
    exact hLt
  exact (isLiteralIPFeasible_iff_isIPFeasible_of_lt hA hLt').mpr
    (isIPFeasible_canonicalAssignment hB hA hx hL0 (le_of_lt hLt))

private lemma eq_ite_of_iff_one {t : ℝ} {P : Prop} [Decidable P]
    (hb : IsBinary t) (h : t = 1 ↔ P) :
    t = if P then 1 else 0 := by
  split_ifs with hp
  · exact h.mpr hp
  · exact hb.eq_zero_of_ne_one fun h1 ↦ hp (h.mp h1)

/-- For any binary selection vector `x` and threshold `0 ≤ L ≤ K`, there is a unique
confusion-matrix assignment with `s.x = x` and `s.threshold = L` satisfying `IsIPFeasible`. -/
theorem existsUnique_confusionAssignment_of_isIPFeasible
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {x : Fin K → ℝ} (hx : ∀ k, IsBinary (x k))
    {L : ℤ} (hL0 : 0 ≤ L) (hLK : L ≤ (K : ℤ)) :
    ∃! s : ConfusionAssignment N₁ N₀ K,
      s.x = x ∧ s.threshold = L ∧ IsIPFeasible B A s := by
  classical
  refine ⟨canonicalAssignment B A x L,
    ⟨canonicalAssignment_x B A x L, canonicalAssignment_threshold B A x L,
      isIPFeasible_canonicalAssignment hB hA hx hL0 hLK⟩, ?_⟩
  rintro s ⟨rfl, rfl, hs⟩
  obtain ⟨_, _, hPos, hNeg⟩ := (isIPFeasible_iff_threshold hB hA s).mp hs
  ext k
  · simp
  · simp only [canonicalAssignment_tPos]
    exact eq_ite_of_iff_one (hPos k).2.1 (hPos k).1
  · simp only [canonicalAssignment_fNeg]
    rw [(hPos k).2.2, eq_ite_of_iff_one (hPos k).2.1 (hPos k).1]
    split_ifs <;> norm_num
  · simp only [canonicalAssignment_tNeg]
    exact eq_ite_of_iff_one (hNeg k).2.1 (hNeg k).1
  · simp only [canonicalAssignment_fPos]
    rw [(hNeg k).2.2, eq_ite_of_iff_one (hNeg k).2.1 (hNeg k).1]
    split_ifs <;> norm_num
  · simp

private lemma card_filter_castAdd_eq {N₁ N₀ : ℕ}
    (P : Fin N₁ → Prop) (Q : Fin (N₁ + N₀) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hLeft : ∀ i : Fin N₁, P i ↔ Q (Fin.castAdd N₀ i))
    (hRight : ∀ j : Fin N₀, ¬ Q (Fin.natAdd N₁ j)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun i _ ↦ Fin.castAdd N₀ i)
    (fun i hi ↦ by simp_all) (fun _ _ _ _ h ↦ Fin.castAdd_injective N₁ N₀ h) fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  induction p using Fin.addCases with
  | left i => exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hLeft i).mpr hp⟩, rfl⟩
  | right j => exact absurd hp (hRight j)

private lemma card_filter_natAdd_eq {N₁ N₀ : ℕ}
    (P : Fin N₀ → Prop) (Q : Fin (N₁ + N₀) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hLeft : ∀ i : Fin N₁, ¬ Q (Fin.castAdd N₀ i))
    (hRight : ∀ j : Fin N₀, P j ↔ Q (Fin.natAdd N₁ j)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun j _ ↦ Fin.natAdd N₁ j)
    (fun j hj ↦ by simp_all) (fun _ _ _ _ h ↦ Fin.natAdd_injective N₀ N₁ h) fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  induction p using Fin.addCases with
  | left i => exact absurd hp (hLeft i)
  | right j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hRight j).mpr hp⟩, rfl⟩

/-- Table 1 correspondence: under `IsIPFeasible B A s` for binary prediction matrices `B, A`,
`s.toConfusionMatrix` agrees entrywise with `confusionMatrixOfClassifier` applied to
`datasetTruth N₁ N₀` and `ensemblePredict B A s.x s.threshold`. -/
theorem toConfusionMatrix_eq_confusionMatrixOfClassifier
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hB : IsBinaryMatrix B) (hA : IsBinaryMatrix A)
    {s : ConfusionAssignment N₁ N₀ K} (hs : IsIPFeasible B A s) :
    s.toConfusionMatrix =
      confusionMatrixOfClassifier (datasetTruth N₁ N₀) (ensemblePredict B A s.x s.threshold) := by
  classical
  obtain ⟨_, _, hPos, hNeg⟩ := (isIPFeasible_iff_threshold hB hA s).mp hs
  ext
  · rw [ConfusionAssignment.toConfusionMatrix_tp, tp_confusionMatrixOfClassifier]
    refine card_filter_castAdd_eq _ _ (fun i ↦ by simp [(hPos i).1]) (fun j ↦ by simp)
  · rw [ConfusionAssignment.toConfusionMatrix_fn, fn_confusionMatrixOfClassifier]
    refine card_filter_castAdd_eq _ _ (fun i ↦ ?_) (fun j ↦ by simp)
    obtain ⟨ht, hbin, hf⟩ := hPos i
    rw [hf, eq_ite_of_iff_one hbin ht]
    by_cases hlt : (s.threshold : ℝ) < posVotes B s.x i <;> simp [hlt]
  · rw [ConfusionAssignment.toConfusionMatrix_fp, fp_confusionMatrixOfClassifier]
    refine card_filter_natAdd_eq _ _ (fun i ↦ by simp) (fun j ↦ ?_)
    obtain ⟨ht, hbin, hf⟩ := hNeg j
    rw [hf, eq_ite_of_iff_one hbin ht]
    by_cases hle : negVotes A s.x j ≤ (s.threshold : ℝ)
    · simp [hle]
    · have hlt : (s.threshold : ℝ) < negVotes A s.x j := not_le.mp hle
      simp [hle, hlt]
  · rw [ConfusionAssignment.toConfusionMatrix_tn, tn_confusionMatrixOfClassifier]
    refine card_filter_natAdd_eq _ _ (fun i ↦ by simp) (fun j ↦ by simp [(hNeg j).1, not_lt])

end Constraints

/-! ### Confusion-matrix partition identities -/

section PartitionIdentities

namespace ConfusionAssignment

variable {N₁ N₀ K : ℕ}

/-- Positive-class partition identity `T⁺ + F⁻ = N₁` under `\eqref{mi3}`. -/
theorem truePositives_add_falseNegatives {s : ConfusionAssignment N₁ N₀ K}
    (h : IsPosPartition s) :
    s.truePositives + s.falseNegatives = (N₁ : ℝ) := by
  rw [isPosPartition_iff] at h
  rw [truePositives_def, falseNegatives_def, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ h i]
  simp

/-- Negative-class partition identity `T⁻ + F⁺ = N₀` under `\eqref{mi6}`. -/
theorem trueNegatives_add_falsePositives {s : ConfusionAssignment N₁ N₀ K}
    (h : IsNegPartition s) :
    s.trueNegatives + s.falsePositives = (N₀ : ℝ) := by
  rw [isNegPartition_iff] at h
  have h' : ∀ j, s.tNeg j + s.fPos j = 1 := fun j ↦ by linarith [h j]
  rw [trueNegatives_def, falsePositives_def, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ ↦ h' j]
  simp

/-- Nonnegativity of `truePositives` when variable domains are binary. -/
theorem truePositives_nonneg {s : ConfusionAssignment N₁ N₀ K}
    (h : IsBinaryVariables s) : 0 ≤ s.truePositives := by
  rw [isBinaryVariables_iff] at h
  rw [truePositives_def]
  exact Finset.sum_nonneg fun i _ ↦ (h.2.1 i).1.nonneg

/-- Nonnegativity of `falseNegatives` when variable domains are binary. -/
theorem falseNegatives_nonneg {s : ConfusionAssignment N₁ N₀ K}
    (h : IsBinaryVariables s) : 0 ≤ s.falseNegatives := by
  rw [isBinaryVariables_iff] at h
  rw [falseNegatives_def]
  exact Finset.sum_nonneg fun i _ ↦ (h.2.1 i).2.nonneg

/-- Nonnegativity of `trueNegatives` when variable domains are binary. -/
theorem trueNegatives_nonneg {s : ConfusionAssignment N₁ N₀ K}
    (h : IsBinaryVariables s) : 0 ≤ s.trueNegatives := by
  rw [isBinaryVariables_iff] at h
  rw [trueNegatives_def]
  exact Finset.sum_nonneg fun j _ ↦ (h.2.2 j).1.nonneg

/-- Nonnegativity of `falsePositives` when variable domains are binary. -/
theorem falsePositives_nonneg {s : ConfusionAssignment N₁ N₀ K}
    (h : IsBinaryVariables s) : 0 ≤ s.falsePositives := by
  rw [isBinaryVariables_iff] at h
  rw [falsePositives_def]
  exact Finset.sum_nonneg fun j _ ↦ (h.2.2 j).2.nonneg

/-- Upper bound `T⁺ ≤ N₁` under `\eqref{mi3}` and binary variables. -/
theorem truePositives_le {s : ConfusionAssignment N₁ N₀ K}
    (hPart : IsPosPartition s) (hBin : IsBinaryVariables s) :
    s.truePositives ≤ (N₁ : ℝ) := by
  have h1 := truePositives_add_falseNegatives hPart
  have h2 := falseNegatives_nonneg hBin
  linarith

/-- Upper bound `T⁻ ≤ N₀` under `\eqref{mi6}` and binary variables. -/
theorem trueNegatives_le {s : ConfusionAssignment N₁ N₀ K}
    (hPart : IsNegPartition s) (hBin : IsBinaryVariables s) :
    s.trueNegatives ≤ (N₀ : ℝ) := by
  have h1 := trueNegatives_add_falsePositives hPart
  have h2 := falsePositives_nonneg hBin
  linarith

end ConfusionAssignment

end PartitionIdentities

end Papers.arxiv_2205_01088
