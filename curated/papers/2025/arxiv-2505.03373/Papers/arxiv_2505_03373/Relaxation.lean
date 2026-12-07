module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Hu, Xiaoming Yuan, "SPAP: Structured
   Pruning via Alternating Optimization and Penalty Methods", arXiv:2505.03373 (v1),
   https://arxiv.org/abs/2505.03373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.GatedLinearUnit
public import PaperLib.Optimization.Convex.Tikhonov.MatrixRidgeOptimality

/-!
# Structured Pruning Formulation and Exact Continuous Relaxation (SPAP Section 3.1)

This module formalizes Section 3.1 and Appendix A of Hanyu Hu and Xiaoming Yuan, *"SPAP:
Structured Pruning via
Alternating Optimization and Penalty Methods"* (`arXiv:2505.03373v1`), covering:

1. **Swish-GLU rank-one decomposition and structured pruning invariance**: connecting
   `NeuralNetwork.swishGluForward` to neuron-wise rank-one terms, simultaneous column-and-row
   zeroing invariance (`Wdown * diag(s) = 0`), and injective submatrix compression invariance.
2. **Mixed-integer structured pruning problem (`\eqref{eq:structured_prune_model}`) and continuous
   relaxation (`\eqref{eq:structured-relaxed}`)**: Frobenius reconstruction objective
   `pruneObj X Y W = (1/2) * ‖W * X - Y‖_F^2`, binary mask constraints
   `IsBinaryMask s lam` (`s ∈ {0, 1}^n`, `∑ i, s i = lam`), box-simplex constraints
   `IsRelaxedMask s lam` (`s ∈ [0, 1]^n`, `∑ i, s i = lam`), and bilinear zero-column constraints
   `W * Matrix.diagonal s = 0`.
3. **Exact relaxation theorem and existence**: proving
   `lam ≤ (pruneSupport s).card` for every relaxed mask `s` (so `lam`-subsets of
   `pruneSupport s` always exist), constructive binary reconstruction from any `lam`-subset
   `J ⊆ pruneSupport s_hat`, bidirectional global optimality equivalence between the mixed-integer
   and continuous formulations, and unconditional existence of global minimizers whenever `lam ≤ n`.

## Main declarations

- **GLU decomposition and pruning invariance**:
  `Papers.arxiv_2505_03373.gluNeuronDecomposition`,
  `Papers.arxiv_2505_03373.swishGluZeroingInvariance`,
  `Papers.arxiv_2505_03373.swishGluCompressionInvariance`.
- **Pruning objective, masks, and optimality predicates**:
  `Papers.arxiv_2505_03373.pruneObj`, `Papers.arxiv_2505_03373.pruneSupport`,
  `Papers.arxiv_2505_03373.maskOfSubset`, `Papers.arxiv_2505_03373.IsBinaryMask`,
  `Papers.arxiv_2505_03373.IsRelaxedMask`, `Papers.arxiv_2505_03373.IsPruneFeasible`,
  `Papers.arxiv_2505_03373.IsRelaxedFeasible`, `Papers.arxiv_2505_03373.IsPruneOptimal`,
  `Papers.arxiv_2505_03373.IsRelaxedOptimal`, `Papers.arxiv_2505_03373.pruneZeroColsMin`.
- **Exact relaxation equivalence and existence**:
  `Papers.arxiv_2505_03373.card_pruneSupport_ge_of_isRelaxedMask`,
  `Papers.arxiv_2505_03373.structured_relaxation`,
  `Papers.arxiv_2505_03373.exists_binary_optimal_of_isRelaxedOptimal`,
  `Papers.arxiv_2505_03373.isPruneOptimal_iff_isRelaxedOptimal_of_isBinaryMask`,
  `Papers.arxiv_2505_03373.exists_isPruneOptimal_of_isRelaxedOptimal`,
  `Papers.arxiv_2505_03373.exists_isRelaxedOptimal_of_isPruneOptimal`,
  `Papers.arxiv_2505_03373.pruneObj_eq_of_isPruneOptimal_of_isRelaxedOptimal`,
  `Papers.arxiv_2505_03373.exists_isPruneOptimal`,
  `Papers.arxiv_2505_03373.exists_isRelaxedOptimal`.
- **Concrete witness**: `Papers.arxiv_2505_03373.relaxation_fin_three_witness`.

## Source correspondence

From `SPAP.tex` (`arXiv:2505.03373v1`):
- Section 3.1 Eqs (1)–(2): `gluNeuronDecomposition`, `swishGluZeroingInvariance`,
  `swishGluCompressionInvariance`.
- Section 3.1 `\eqref{eq:structured_prune_model}` & `\eqref{eq:structured-relaxed}`: `pruneObj`,
  `pruneSupport`, `maskOfSubset`, `IsBinaryMask`, `IsRelaxedMask`, `IsPruneFeasible`,
  `IsRelaxedFeasible`, `IsPruneOptimal`, `IsRelaxedOptimal`.
- Theorem 1 & Appendix A:
  `card_pruneSupport_ge_of_isRelaxedMask`, `structured_relaxation`,
  `exists_binary_optimal_of_isRelaxedOptimal`,
  `isPruneOptimal_iff_isRelaxedOptimal_of_isBinaryMask`,
  `exists_isPruneOptimal_of_isRelaxedOptimal`, `exists_isRelaxedOptimal_of_isPruneOptimal`,
  `pruneObj_eq_of_isPruneOptimal_of_isRelaxedOptimal`, `exists_isPruneOptimal`,
  `exists_isRelaxedOptimal`.

## Formalization Notes

None for Section 3.1 or Appendix A (noting that line 204 of `SPAP.tex` writes
`X ∈ ℝ^{n × p}` in prose for the conformable input matrix `X ∈ ℝ^{m × p}` used in
`W_up X`, `W_gate X`, and line 349).
-/

@[expose] public section

namespace Papers.arxiv_2505_03373

open scoped Matrix Matrix.Norms.Frobenius
open PaperLib

section GluStructuredCorrespondence

/-- **Rank-one neuron decomposition** of the Swish-GLU forward pass (`SPAP.tex` Eq. (2)):
`swishGluForward Wdown Wup Wgate X = ∑ i, gluNeuronTerm swish Wdown Wup Wgate X i`. -/
theorem gluNeuronDecomposition {m n p : Type*} [Fintype m] [Fintype n]
    (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ) (X : Matrix m p ℝ) :
    NeuralNetwork.swishGluForward Wdown Wup Wgate X =
      ∑ i : n, NeuralNetwork.gluNeuronTerm NeuralNetwork.swish Wdown Wup Wgate X i :=
  NeuralNetwork.gluForward_eq_sum_gluNeuronTerm NeuralNetwork.swish Wdown Wup Wgate X

/-- **Simultaneous column-and-row pruning invariance**: when `Wdown * Matrix.diagonal s = 0`,
zeroing the columns of `Wdown` and rows of `Wup` and `Wgate` where `s i ≠ 0` preserves the exact
Swish-GLU output. -/
theorem swishGluZeroingInvariance {m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ)
    (X : Matrix m p ℝ) {s : n → ℝ} (hs : Wdown * Matrix.diagonal s = 0) :
    NeuralNetwork.swishGluForward
        (NeuralNetwork.gluZeroCols Wdown s)
        (NeuralNetwork.gluZeroRows Wup s)
        (NeuralNetwork.gluZeroRows Wgate s) X =
      NeuralNetwork.swishGluForward Wdown Wup Wgate X :=
  NeuralNetwork.gluForward_zeroCols_zeroRows_of_mul_diagonal_eq_zero
    NeuralNetwork.swish hs Wup Wgate X

/-- **Submatrix compression invariance**: extracting active columns of `Wdown` and active rows
of `Wup` and `Wgate` along an injection `ι : r → n` whose complement has zero columns in `Wdown`
preserves the exact Swish-GLU forward pass. -/
theorem swishGluCompressionInvariance {m n r p : Type*} [Fintype m] [Fintype n] [Fintype r]
    (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ)
    (X : Matrix m p ℝ) {ι : r → n} (hι : Function.Injective ι)
    (hzero : ∀ j : n, j ∉ Set.range ι → ∀ a : m, Wdown a j = 0) :
    NeuralNetwork.swishGluForward
        (NeuralNetwork.gluPruneCols Wdown ι)
        (NeuralNetwork.gluPruneRows Wup ι)
        (NeuralNetwork.gluPruneRows Wgate ι) X =
      NeuralNetwork.swishGluForward Wdown Wup Wgate X :=
  NeuralNetwork.gluForward_pruneCols_pruneRows
    NeuralNetwork.swish hι hzero Wup Wgate X

end GluStructuredCorrespondence

section PruneModelAndRelaxation

/-- Frobenius layer-wise pruning objective `(1/2) * ‖W * X - Y‖_F^2`
(`\eqref{eq:structured_prune_obj}`). -/
noncomputable def pruneObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (W : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖W * X - Y‖ ^ 2

/-- Unfolded definition of `Papers.arxiv_2505_03373.pruneObj`. -/
theorem pruneObj_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (W : Matrix m n ℝ) :
    pruneObj X Y W = (1 / 2 : ℝ) * ‖W * X - Y‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2505_03373.pruneObj`. -/
theorem pruneObj_nonneg {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (W : Matrix m n ℝ) :
    0 ≤ pruneObj X Y W := by
  rw [pruneObj_def]
  positivity

/-- Identification of `pruneObj` with `Optimization.weightedRidgeObj` at zero column weights. -/
theorem pruneObj_eq_weightedRidgeObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (W : Matrix m n ℝ) :
    pruneObj X Y W = Optimization.weightedRidgeObj X Y (fun _ ↦ 0) W := by
  rw [pruneObj_def, Optimization.weightedRidgeObj_def]
  simp

/-- Finite support `supp(s) = {i | s i ≠ 0}` of a pruning indicator vector `s : n → ℝ`. -/
noncomputable def pruneSupport {n : Type*} [Fintype n] (s : n → ℝ) : Finset n := by
  classical
  exact Finset.univ.filter (fun i ↦ s i ≠ 0)

@[simp, grind =]
theorem mem_pruneSupport {n : Type*} [Fintype n] (s : n → ℝ) (i : n) :
    i ∈ pruneSupport s ↔ s i ≠ 0 := by
  classical
  change i ∈ Finset.univ.filter (fun i ↦ s i ≠ 0) ↔ s i ≠ 0
  simp

/-- Unfolded definition of `Papers.arxiv_2505_03373.pruneSupport`. -/
theorem pruneSupport_def {n : Type*} [Fintype n] (s : n → ℝ) :
    pruneSupport s = Finset.univ.filter (fun i ↦ s i ≠ 0) := by
  ext i
  simp

/-- Binary indicator vector `1_J : n → ℝ` associated with a subset `J : Finset n`. -/
noncomputable def maskOfSubset {n : Type*} (J : Finset n) (i : n) : ℝ := by
  classical
  exact if i ∈ J then 1 else 0

@[simp]
theorem maskOfSubset_eq_zero_iff {n : Type*} (J : Finset n) (i : n) :
    maskOfSubset J i = 0 ↔ i ∉ J := by
  classical
  change (if i ∈ J then (1 : ℝ) else 0) = 0 ↔ i ∉ J
  simp

@[simp]
theorem maskOfSubset_eq_one_iff {n : Type*} (J : Finset n) (i : n) :
    maskOfSubset J i = 1 ↔ i ∈ J := by
  classical
  change (if i ∈ J then (1 : ℝ) else 0) = 1 ↔ i ∈ J
  simp

/-- Unfolded definition of `Papers.arxiv_2505_03373.maskOfSubset`. -/
theorem maskOfSubset_def {n : Type*} [DecidableEq n] (J : Finset n) (i : n) :
    maskOfSubset J i = if i ∈ J then 1 else 0 := by
  by_cases hi : i ∈ J <;> simp [hi]

@[simp]
theorem sum_maskOfSubset_mul {n : Type*} [Fintype n] (J : Finset n) (c : n → ℝ) :
    (∑ i : n, maskOfSubset J i * c i) = ∑ i ∈ J, c i := by
  classical
  change (∑ i : n, (if i ∈ J then (1 : ℝ) else 0) * c i) = ∑ i ∈ J, c i
  simp

@[simp]
theorem sum_maskOfSubset {n : Type*} [Fintype n] (J : Finset n) :
    (∑ i : n, maskOfSubset J i) = (J.card : ℝ) := by
  simpa using sum_maskOfSubset_mul J (fun _ ↦ 1)

@[simp]
theorem pruneSupport_maskOfSubset {n : Type*} [Fintype n] (J : Finset n) :
    pruneSupport (maskOfSubset J) = J := by
  ext i
  simp

/-- Binary cardinality-constrained pruning mask `s ∈ {0, 1}^n` with `∑ i, s i = lam`
(`\eqref{eq:simplex}` and `\eqref{eq:binary}`). -/
def IsBinaryMask {n : Type*} [Fintype n] (s : n → ℝ) (lam : ℕ) : Prop :=
  (∀ i : n, s i = 0 ∨ s i = 1) ∧ ∑ i : n, s i = (lam : ℝ)

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsBinaryMask`. -/
theorem isBinaryMask_iff {n : Type*} [Fintype n] (s : n → ℝ) (lam : ℕ) :
    IsBinaryMask s lam ↔ (∀ i : n, s i = 0 ∨ s i = 1) ∧ ∑ i : n, s i = (lam : ℝ) := Iff.rfl

/-- Continuous box-simplex pruning mask `s ∈ [0, 1]^n` with `∑ i, s i = lam`
(`\eqref{eq:relaxed-sparsity}` and `\eqref{eq:relaxed-binary}`). -/
def IsRelaxedMask {n : Type*} [Fintype n] (s : n → ℝ) (lam : ℕ) : Prop :=
  (∀ i : n, s i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : n, s i = (lam : ℝ)

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsRelaxedMask`. -/
theorem isRelaxedMask_iff {n : Type*} [Fintype n] (s : n → ℝ) (lam : ℕ) :
    IsRelaxedMask s lam ↔ (∀ i : n, s i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : n, s i = (lam : ℝ) :=
  Iff.rfl

/-- Every binary mask satisfies the continuous box-simplex relaxation constraints. -/
theorem isBinaryMask_imp_isRelaxedMask {n : Type*} [Fintype n] {s : n → ℝ} {lam : ℕ}
    (hs : IsBinaryMask s lam) :
    IsRelaxedMask s lam := by
  refine ⟨fun i ↦ ?_, hs.2⟩
  rcases hs.1 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Any `lam`-element subset `J : Finset n` induces a binary mask `maskOfSubset J`. -/
theorem isBinaryMask_maskOfSubset {n : Type*} [Fintype n] {J : Finset n} {lam : ℕ}
    (hJ : J.card = lam) :
    IsBinaryMask (maskOfSubset J) lam := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ J
    · exact Or.inr ((maskOfSubset_eq_one_iff J i).mpr hi)
    · exact Or.inl ((maskOfSubset_eq_zero_iff J i).mpr hi)
  · rw [sum_maskOfSubset, hJ]

/-- Any `lam`-element subset `J : Finset n` induces a relaxed mask `maskOfSubset J`. -/
theorem isRelaxedMask_maskOfSubset {n : Type*} [Fintype n] {J : Finset n} {lam : ℕ}
    (hJ : J.card = lam) :
    IsRelaxedMask (maskOfSubset J) lam :=
  isBinaryMask_imp_isRelaxedMask (isBinaryMask_maskOfSubset hJ)

/-- Any binary mask equals `maskOfSubset (pruneSupport s)` and has `(pruneSupport s).card = lam`. -/
theorem eq_maskOfSubset_pruneSupport_of_isBinaryMask {n : Type*} [Fintype n]
    {s : n → ℝ} {lam : ℕ} (hs : IsBinaryMask s lam) :
    s = maskOfSubset (pruneSupport s) ∧ (pruneSupport s).card = lam := by
  have hmask : s = maskOfSubset (pruneSupport s) := by
    ext i
    rcases hs.1 i with h0 | h1
    · have hnot : i ∉ pruneSupport s := by simp [h0]
      rw [h0, (maskOfSubset_eq_zero_iff (pruneSupport s) i).mpr hnot]
    · have hmem : i ∈ pruneSupport s := by simp [h1]
      rw [h1, (maskOfSubset_eq_one_iff (pruneSupport s) i).mpr hmem]
  have hsum : (∑ i : n, s i) = ((pruneSupport s).card : ℝ) := by
    conv_lhs => rw [hmask]
    exact sum_maskOfSubset (pruneSupport s)
  have hcard : (pruneSupport s).card = lam := by
    exact_mod_cast hsum.symm.trans hs.2
  exact ⟨hmask, hcard⟩

/-- Lower bound `lam ≤ (pruneSupport s).card` for every continuous box-simplex mask `s`: since each
nonzero entry is at most `1`, `lam = ∑ i, s i ≤ (pruneSupport s).card`. -/
theorem card_pruneSupport_ge_of_isRelaxedMask {n : Type*} [Fintype n]
    {s : n → ℝ} {lam : ℕ} (hs : IsRelaxedMask s lam) :
    lam ≤ (pruneSupport s).card := by
  classical
  have hle : (lam : ℝ) ≤ ((pruneSupport s).card : ℝ) := by
    rw [← hs.2]
    have hpt : ∀ i : n, s i ≤ (if i ∈ pruneSupport s then (1 : ℝ) else 0) := by
      intro i
      by_cases hi : i ∈ pruneSupport s
      · simp [hi, (hs.1 i).2]
      · have hzero : s i = 0 := by simpa using hi
        simp [hi, hzero]
    calc
      ∑ i : n, s i ≤ ∑ i : n, (if i ∈ pruneSupport s then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
      _ = ((pruneSupport s).card : ℝ) := by rw [Finset.sum_boole, Finset.filter_univ_mem]
  exact_mod_cast hle

/-- Every relaxed mask `s` admits at least one `lam`-element subset `J ⊆ pruneSupport s`. -/
theorem exists_subset_pruneSupport_of_isRelaxedMask {n : Type*} [Fintype n]
    {s : n → ℝ} {lam : ℕ} (hs : IsRelaxedMask s lam) :
    ∃ J : Finset n, J ⊆ pruneSupport s ∧ J.card = lam :=
  Finset.exists_subset_card_eq (card_pruneSupport_ge_of_isRelaxedMask hs)

/-- Feasibility predicate for the mixed-integer structured pruning model
(`\eqref{eq:structured_prune_model}`). -/
def IsPruneFeasible {m n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℕ) (W : Matrix m n ℝ) (s : n → ℝ) : Prop :=
  W * Matrix.diagonal s = 0 ∧ IsBinaryMask s lam

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsPruneFeasible`. -/
theorem isPruneFeasible_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℕ) (W : Matrix m n ℝ) (s : n → ℝ) :
    IsPruneFeasible lam W s ↔
      W * Matrix.diagonal s = 0 ∧ IsBinaryMask s lam := Iff.rfl

/-- Feasibility predicate for the continuous relaxation (`\eqref{eq:structured-relaxed}`). -/
def IsRelaxedFeasible {m n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℕ) (W : Matrix m n ℝ) (s : n → ℝ) : Prop :=
  W * Matrix.diagonal s = 0 ∧ IsRelaxedMask s lam

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℕ) (W : Matrix m n ℝ) (s : n → ℝ) :
    IsRelaxedFeasible lam W s ↔
      W * Matrix.diagonal s = 0 ∧ IsRelaxedMask s lam := Iff.rfl

/-- Every feasible solution of `\eqref{eq:structured_prune_model}` is feasible for the continuous
relaxation `\eqref{eq:structured-relaxed}`. -/
theorem isPruneFeasible_imp_isRelaxedFeasible {m n : Type*} [Fintype n] [DecidableEq n]
    {lam : ℕ} {W : Matrix m n ℝ} {s : n → ℝ} (h : IsPruneFeasible lam W s) :
    IsRelaxedFeasible lam W s :=
  ⟨h.1, isBinaryMask_imp_isRelaxedMask h.2⟩

/-- Global optimality predicate for the mixed-integer structured pruning problem
(`\eqref{eq:structured_prune_model}`). -/
def IsPruneOptimal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℕ)
    (W : Matrix m n ℝ) (s : n → ℝ) : Prop :=
  IsPruneFeasible lam W s ∧
    ∀ W' : Matrix m n ℝ, ∀ s' : n → ℝ, IsPruneFeasible lam W' s' →
      pruneObj X Y W ≤ pruneObj X Y W'

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsPruneOptimal`. -/
theorem isPruneOptimal_iff {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℕ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    IsPruneOptimal X Y lam W s ↔
      IsPruneFeasible lam W s ∧
        ∀ W' : Matrix m n ℝ, ∀ s' : n → ℝ, IsPruneFeasible lam W' s' →
          pruneObj X Y W ≤ pruneObj X Y W' := Iff.rfl

/-- Global optimality predicate for the continuous relaxation (`\eqref{eq:structured-relaxed}`). -/
def IsRelaxedOptimal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℕ)
    (W : Matrix m n ℝ) (s : n → ℝ) : Prop :=
  IsRelaxedFeasible lam W s ∧
    ∀ W' : Matrix m n ℝ, ∀ s' : n → ℝ, IsRelaxedFeasible lam W' s' →
      pruneObj X Y W ≤ pruneObj X Y W'

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsRelaxedOptimal`. -/
theorem isRelaxedOptimal_iff {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℕ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    IsRelaxedOptimal X Y lam W s ↔
      IsRelaxedFeasible lam W s ∧
        ∀ W' : Matrix m n ℝ, ∀ s' : n → ℝ, IsRelaxedFeasible lam W' s' →
          pruneObj X Y W ≤ pruneObj X Y W' := Iff.rfl

end PruneModelAndRelaxation

section RelaxationEquivalence

/-- Entrywise characterization of the bilinear constraint `W * Matrix.diagonal s = 0` (Step 1 of
Appendix A `\label{proof_relaxation}`): every column `i` with `s i ≠ 0` must be identically zero. -/
theorem mul_diagonal_eq_zero_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (s : n → ℝ) :
    W * Matrix.diagonal s = 0 ↔ ∀ i : n, s i ≠ 0 → ∀ a : m, W a i = 0 := by
  constructor
  · intro h i hsi a
    have hai : (W * Matrix.diagonal s) a i = 0 := congrArg (fun M ↦ M a i) h
    rw [Matrix.mul_diagonal] at hai
    exact (mul_eq_zero.mp hai).resolve_right hsi
  · intro h
    ext a i
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hsi : s i = 0
    · rw [hsi, mul_zero]
    · rw [h i hsi a, zero_mul]

/-- Subset monotonicity of the bilinear constraint: if `W * Matrix.diagonal s = 0` and
`J ⊆ pruneSupport s`, then `W * Matrix.diagonal (maskOfSubset J) = 0` (Step 3 of Appendix A). -/
theorem mul_diagonal_maskOfSubset_eq_zero {m n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix m n ℝ} {s : n → ℝ} (hW : W * Matrix.diagonal s = 0)
    {J : Finset n} (hJ : J ⊆ pruneSupport s) :
    W * Matrix.diagonal (maskOfSubset J) = 0 := by
  rw [mul_diagonal_eq_zero_iff]
  intro i hiJ a
  have hi_mem : i ∈ J := by
    by_contra hi
    exact hiJ ((maskOfSubset_eq_zero_iff J i).mpr hi)
  exact (mul_diagonal_eq_zero_iff W s).mp hW i ((mem_pruneSupport s i).mp (hJ hi_mem)) a

/-- **Exact Continuous Relaxation Theorem** (`SPAP.tex` Theorem 1): for any optimal solution
`(W_hat, s_hat)` of the relaxed
optimization problem `\eqref{eq:structured-relaxed}` and any `lam`-element subset
`J ⊆ pruneSupport s_hat`, setting `s' = maskOfSubset J` yields an optimal solution `(W_hat, s')`
to both `\eqref{eq:structured-relaxed}` and `\eqref{eq:structured_prune_model}` satisfying
`IsBinaryMask s' lam` and `pruneSupport s' = J`. -/
theorem structured_relaxation {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hopt : IsRelaxedOptimal X Y lam W_hat s_hat)
    {J : Finset n} (hJsub : J ⊆ pruneSupport s_hat) (hJcard : J.card = lam) :
    let s' : n → ℝ := maskOfSubset J
    IsRelaxedOptimal X Y lam W_hat s' ∧
      IsPruneOptimal X Y lam W_hat s' ∧
      IsBinaryMask s' lam ∧
      pruneSupport s' = J := by
  intro s'
  have hbin : IsBinaryMask s' lam := isBinaryMask_maskOfSubset hJcard
  have hsupp : pruneSupport s' = J := pruneSupport_maskOfSubset J
  have hdiag : W_hat * Matrix.diagonal s' = 0 :=
    mul_diagonal_maskOfSubset_eq_zero hopt.1.1 hJsub
  have hrel_feas : IsRelaxedFeasible lam W_hat s' :=
    ⟨hdiag, isBinaryMask_imp_isRelaxedMask hbin⟩
  have hbin_feas : IsPruneFeasible lam W_hat s' := ⟨hdiag, hbin⟩
  have hrel_opt : IsRelaxedOptimal X Y lam W_hat s' :=
    ⟨hrel_feas, fun W'' s'' h'' ↦ hopt.2 W'' s'' h''⟩
  have hbin_opt : IsPruneOptimal X Y lam W_hat s' :=
    ⟨hbin_feas, fun W'' s'' h'' ↦ hopt.2 W'' s'' (isPruneFeasible_imp_isRelaxedFeasible h'')⟩
  exact ⟨hrel_opt, hbin_opt, hbin, hsupp⟩

/-- Existential formulation of Theorem 1: for any optimal
solution `(W_hat, s_hat)` of `\eqref{eq:structured-relaxed}` and any `lam`-subset
`J ⊆ pruneSupport s_hat`, there exists an optimal solution `(W', s')` to both
`\eqref{eq:structured-relaxed}` and `\eqref{eq:structured_prune_model}` with `IsBinaryMask s' lam`
and `pruneSupport s' = J`. -/
theorem exists_binary_optimal_of_isRelaxedOptimal {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hopt : IsRelaxedOptimal X Y lam W_hat s_hat)
    {J : Finset n} (hJsub : J ⊆ pruneSupport s_hat) (hJcard : J.card = lam) :
    ∃ W' : Matrix m n ℝ, ∃ s' : n → ℝ,
      IsRelaxedOptimal X Y lam W' s' ∧
      IsPruneOptimal X Y lam W' s' ∧
      IsBinaryMask s' lam ∧
      pruneSupport s' = J :=
  ⟨W_hat, maskOfSubset J, structured_relaxation hopt hJsub hJcard⟩

/-- A binary-mask feasible pair `(W, s)` is optimal for the mixed-integer model
`\eqref{eq:structured_prune_model}` if and only if it is optimal for the continuous relaxation
`\eqref{eq:structured-relaxed}`. -/
theorem isPruneOptimal_iff_isRelaxedOptimal_of_isBinaryMask {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {W : Matrix m n ℝ} {s : n → ℝ} (hs : IsBinaryMask s lam) :
    IsPruneOptimal X Y lam W s ↔ IsRelaxedOptimal X Y lam W s := by
  constructor
  · intro hopt
    refine ⟨isPruneFeasible_imp_isRelaxedFeasible hopt.1, fun W_hat s_hat hhat ↦ ?_⟩
    obtain ⟨J, hJsub, hJcard⟩ := exists_subset_pruneSupport_of_isRelaxedMask hhat.2
    have hdiag_J : W_hat * Matrix.diagonal (maskOfSubset J) = 0 :=
      mul_diagonal_maskOfSubset_eq_zero hhat.1 hJsub
    exact hopt.2 W_hat (maskOfSubset J) ⟨hdiag_J, isBinaryMask_maskOfSubset hJcard⟩
  · intro hopt
    exact ⟨⟨hopt.1.1, hs⟩, fun W' s' h' ↦
      hopt.2 W' s' (isPruneFeasible_imp_isRelaxedFeasible h')⟩

/-- Every relaxed optimal solution `(W_hat, s_hat)` yields a binary optimal solution `(W_hat, s')`
for the mixed-integer problem `\eqref{eq:structured_prune_model}`. -/
theorem exists_isPruneOptimal_of_isRelaxedOptimal {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hopt : IsRelaxedOptimal X Y lam W_hat s_hat) :
    ∃ s' : n → ℝ, IsPruneOptimal X Y lam W_hat s' := by
  obtain ⟨J, hJsub, hJcard⟩ := exists_subset_pruneSupport_of_isRelaxedMask hopt.1.2
  exact ⟨maskOfSubset J, (structured_relaxation hopt hJsub hJcard).2.1⟩

/-- Every mixed-integer optimal solution `(W*, s*)` is also globally optimal for the continuous
relaxation `\eqref{eq:structured-relaxed}`. -/
theorem exists_isRelaxedOptimal_of_isPruneOptimal {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {Wstar : Matrix m n ℝ} {sstar : n → ℝ}
    (hopt : IsPruneOptimal X Y lam Wstar sstar) :
    IsRelaxedOptimal X Y lam Wstar sstar :=
  (isPruneOptimal_iff_isRelaxedOptimal_of_isBinaryMask hopt.1.2).mp hopt

/-- Exact optimal value equality: any mixed-integer minimizer `(W*, s*)` and any continuous
relaxed minimizer `(W_hat, s_hat)` achieve identical objective values. -/
theorem pruneObj_eq_of_isPruneOptimal_of_isRelaxedOptimal {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {Wstar : Matrix m n ℝ} {sstar : n → ℝ}
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hbin : IsPruneOptimal X Y lam Wstar sstar)
    (hrel : IsRelaxedOptimal X Y lam W_hat s_hat) :
    pruneObj X Y Wstar = pruneObj X Y W_hat :=
  le_antisymm
    ((exists_isRelaxedOptimal_of_isPruneOptimal hbin).2 W_hat s_hat hrel.1)
    (hrel.2 Wstar sstar (isPruneFeasible_imp_isRelaxedFeasible hbin.1))

private noncomputable def activeSubmatrix {m n : Type*} (J : Finset n)
    (W : Matrix m n ℝ) : Matrix m {i : n // i ∉ J} ℝ :=
  Matrix.of fun a i ↦ W a i.1

private noncomputable def liftActiveMatrix {m n : Type*} [DecidableEq n] (J : Finset n)
    (U : Matrix m {i : n // i ∉ J} ℝ) : Matrix m n ℝ :=
  Matrix.of fun a i ↦ if hi : i ∈ J then 0 else U a ⟨i, hi⟩

private lemma liftActiveMatrix_mul_diagonal {m n : Type*} [Fintype n]
    [DecidableEq n] (J : Finset n) (U : Matrix m {i : n // i ∉ J} ℝ) :
    liftActiveMatrix J U * Matrix.diagonal (maskOfSubset J) = 0 := by
  rw [mul_diagonal_eq_zero_iff]
  intro i hiJ a
  have hi : i ∈ J := by
    by_contra hnot
    exact hiJ ((maskOfSubset_eq_zero_iff J i).mpr hnot)
  simp [liftActiveMatrix, hi]

private lemma liftActiveMatrix_activeSubmatrix {m n : Type*} [Fintype n]
    [DecidableEq n] {J : Finset n} {W : Matrix m n ℝ}
    (hW : W * Matrix.diagonal (maskOfSubset J) = 0) :
    liftActiveMatrix J (activeSubmatrix J W) = W := by
  ext a i
  by_cases hi : i ∈ J
  · have hzero : W a i = 0 :=
      (mul_diagonal_eq_zero_iff W (maskOfSubset J)).mp hW i
        (by simp [hi]) a
    simp [liftActiveMatrix, hi, hzero]
  · simp [liftActiveMatrix, activeSubmatrix, hi]

private lemma liftActiveMatrix_mul {m n p : Type*} [Fintype n] [DecidableEq n]
    (J : Finset n) (U : Matrix m {i : n // i ∉ J} ℝ) (X : Matrix n p ℝ) :
    liftActiveMatrix J U * X =
      U * (Matrix.of fun (i : {k : n // k ∉ J}) (b : p) ↦ X i.1 b) := by
  ext a b
  simp only [Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : n ↦ i ∈ J)]
  have hzero : (∑ x ∈ Finset.univ.filter (fun i : n ↦ i ∈ J),
      liftActiveMatrix J U a x * X x b) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' : x ∈ J := (Finset.mem_filter.mp hx).2
    simp [liftActiveMatrix, hx']
  rw [hzero, zero_add]
  rw [Finset.sum_subtype (Finset.univ.filter (fun i : n ↦ i ∉ J))
    (p := fun i : n ↦ i ∉ J) (fun x ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [liftActiveMatrix, i.2]

/-- Optimal column-masked weight matrix `pruneZeroColsMin X Y J` minimizing `pruneObj X Y W`
subject to `W * Matrix.diagonal (maskOfSubset J) = 0` via Moore--Penrose pseudoinverse on the
unpruned columns `i ∉ J`. -/
noncomputable def pruneZeroColsMin {m n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (J : Finset n) : Matrix m n ℝ :=
  let Xact : Matrix {i : n // i ∉ J} p ℝ := Matrix.of fun i b ↦ X i.1 b
  let Uopt := Optimization.weightedRidgePinvSol Xact Y (fun _ ↦ 0)
  Matrix.of fun a i ↦ if hi : i ∈ J then 0 else Uopt a ⟨i, hi⟩

/-- `pruneZeroColsMin X Y J` satisfies the bilinear constraint
`W * Matrix.diagonal (maskOfSubset J) = 0`. -/
theorem pruneZeroColsMin_mul_diagonal {m n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (J : Finset n) :
    pruneZeroColsMin X Y J * Matrix.diagonal (maskOfSubset J) = 0 :=
  liftActiveMatrix_mul_diagonal J _

/-- Global optimality of `pruneZeroColsMin X Y J` over all matrices `W` with
`W * Matrix.diagonal (maskOfSubset J) = 0`. -/
theorem isMinOn_pruneZeroColsMin {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (J : Finset n)
    {W : Matrix m n ℝ} (hW : W * Matrix.diagonal (maskOfSubset J) = 0) :
    pruneObj X Y (pruneZeroColsMin X Y J) ≤ pruneObj X Y W := by
  let Xact : Matrix {i : n // i ∉ J} p ℝ := Matrix.of fun i b ↦ X i.1 b
  let Uopt := Optimization.weightedRidgePinvSol Xact Y (fun _ ↦ 0)
  have hmin := Optimization.isMinOn_weightedRidgePinvSol (X := Xact) (d := fun _ ↦ (0 : ℝ))
    (fun _ ↦ le_rfl) Y (Set.mem_univ (activeSubmatrix J W))
  have hsub : liftActiveMatrix J Uopt = pruneZeroColsMin X Y J := rfl
  have h1 : pruneObj X Y (pruneZeroColsMin X Y J) =
      Optimization.weightedRidgeObj Xact Y (fun _ ↦ 0) Uopt := by
    rw [pruneObj_def, Optimization.weightedRidgeObj_def]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    rw [← hsub, liftActiveMatrix_mul]
  have h2 : pruneObj X Y W =
      Optimization.weightedRidgeObj Xact Y (fun _ ↦ 0) (activeSubmatrix J W) := by
    rw [pruneObj_def, Optimization.weightedRidgeObj_def]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    conv_lhs => rw [← liftActiveMatrix_activeSubmatrix hW, liftActiveMatrix_mul]
  rw [h1, h2]
  exact hmin

/-- **Unconditional existence of global minimizers for `\eqref{eq:structured_prune_model}`**:
for any conformable matrices `X, Y` and sparsity target `lam ≤ Fintype.card n`, the mixed-integer
structured pruning problem attains a global minimum `(W*, s*)`. -/
theorem exists_isPruneOptimal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {lam : ℕ} (hlam : lam ≤ Fintype.card n) :
    ∃ Wstar : Matrix m n ℝ, ∃ sstar : n → ℝ, IsPruneOptimal X Y lam Wstar sstar := by
  classical
  let S : Finset (Finset n) := Finset.univ.powersetCard lam
  have hSne : S.Nonempty := by
    obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq (by simpa using hlam : lam ≤ Finset.univ.card)
    exact ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩⟩
  obtain ⟨J₀, hJ₀mem, hJ₀min⟩ :=
    Finset.exists_min_image S (fun J ↦ pruneObj X Y (pruneZeroColsMin X Y J)) hSne
  have hJ₀card : J₀.card = lam := (Finset.mem_powersetCard.mp hJ₀mem).2
  refine ⟨pruneZeroColsMin X Y J₀, maskOfSubset J₀,
    ⟨pruneZeroColsMin_mul_diagonal X Y J₀, isBinaryMask_maskOfSubset hJ₀card⟩, ?_⟩
  intro W' s' h'
  obtain ⟨hmask', hcard'⟩ := eq_maskOfSubset_pruneSupport_of_isBinaryMask h'.2
  let J' := pruneSupport s'
  have hJ'mem : J' ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J', hcard'⟩
  have hW'diag : W' * Matrix.diagonal (maskOfSubset J') = 0 := by
    simpa [J', ← hmask'] using h'.1
  exact le_trans (hJ₀min J' hJ'mem) (isMinOn_pruneZeroColsMin X Y J' hW'diag)

/-- **Unconditional existence of global minimizers for `\eqref{eq:structured-relaxed}`**:
for any conformable matrices `X, Y` and sparsity target `lam ≤ Fintype.card n`, the continuous
relaxation attains a global minimum. -/
theorem exists_isRelaxedOptimal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {lam : ℕ} (hlam : lam ≤ Fintype.card n) :
    ∃ W_hat : Matrix m n ℝ, ∃ s_hat : n → ℝ, IsRelaxedOptimal X Y lam W_hat s_hat := by
  obtain ⟨Wstar, sstar, hopt⟩ := exists_isPruneOptimal X Y hlam
  exact ⟨Wstar, sstar, exists_isRelaxedOptimal_of_isPruneOptimal hopt⟩

end RelaxationEquivalence

section Witnesses

/-- Concrete `Fin 3` witness verifying joint hypotheses of `structured_relaxation` on a
fractional relaxed minimizer `s_hat = (1/2, 1/2, 0)` (`lam = 1`). -/
theorem relaxation_fin_three_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Y₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun a b ↦
      if b = (2 : Fin 3) then (a.1 : ℝ) + 1 else 0
    let W₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun a i ↦
      if i = (2 : Fin 3) then (a.1 : ℝ) + 1 else 0
    let s_hat : Fin 3 → ℝ := fun i ↦ if i = (2 : Fin 3) then 0 else (1 / 2 : ℝ)
    IsRelaxedOptimal X Y₀ 1 W₀ s_hat ∧
    IsPruneOptimal X Y₀ 1 W₀ (maskOfSubset ({(0 : Fin 3)} : Finset (Fin 3))) ∧
    pruneObj X Y₀ W₀ = 0 := by
  intro X Y₀ W₀ s_hat
  have hdiag₀ : W₀ * Matrix.diagonal s_hat = 0 := by
    rw [mul_diagonal_eq_zero_iff]
    intro i hi a
    fin_cases i <;> simp [W₀, s_hat] at hi ⊢
  have hmask₀ : IsRelaxedMask s_hat 1 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [s_hat] <;> norm_num
    · rw [Fin.sum_univ_three]
      simp [s_hat]
      norm_num
  have hobj₀ : pruneObj X Y₀ W₀ = 0 := by
    have hmul : W₀ * X = Y₀ := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [W₀, X, Y₀, Matrix.mul_apply]
    rw [pruneObj_def, hmul, sub_self, norm_zero]
    norm_num
  have hrel : IsRelaxedOptimal X Y₀ 1 W₀ s_hat := by
    refine ⟨⟨hdiag₀, hmask₀⟩, fun W' s' _ ↦ ?_⟩
    rw [hobj₀]
    exact pruneObj_nonneg X Y₀ W'
  have hsub : ({(0 : Fin 3)} : Finset (Fin 3)) ⊆ pruneSupport s_hat := by
    intro i hi
    simp only [Finset.mem_singleton] at hi
    rw [hi, mem_pruneSupport]
    simp [s_hat]
  have hthm := structured_relaxation hrel hsub (Finset.card_singleton (0 : Fin 3))
  exact ⟨hrel, hthm.2.1, hobj₀⟩

end Witnesses

end Papers.arxiv_2505_03373
