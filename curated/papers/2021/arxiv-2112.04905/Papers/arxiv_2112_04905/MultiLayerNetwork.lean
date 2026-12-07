module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Anastasios Kyrillidis,
   "i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery", arXiv:2112.04905 (v1),
   https://arxiv.org/abs/2112.04905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04905.TwoLayerConvergence

/-!
# Multi-Layer Network Extension and Greedy Layer-by-Layer i-SpaSP Convergence

This module formalizes the multi-layer ReLU feed-forward extension (Theorem 5
`\label{T:multi_layer}` and Appendix B.5 `\label{A:multi_layer}`) of `arXiv:2112.04905v1`:

1. **Multi-layer ReLU forward pass and greedy layer-by-layer pruning**: `multiLayerDenseHidden`,
   `multiLayerDenseOutput`, `multiLayerPrunedHidden`, `multiLayerPrunedOutput`, and
   `multiLayerResidual`, reducing at depth `L = 1` to `twoLayerNet` and `iSpaSPResidual`.
2. **Appendix B.5 ReLU counterexample and Lipschitz replacement**:
   `relu_colSum_sub_not_le_relu_sub` refutes step `(ii)` of Appendix B.5 (which asserts
   `‖μ(σ(U) - σ(U'))‖₁ ≤ ‖μ(σ(U - U'))‖₁`), and `matrixVecL1Norm_reluMatrix_sub_le` /
   `vecL1Norm_colSum_reluMatrix_sub_le` establish the valid $1$-Lipschitz bound via
   `NeuralNetwork.lipschitzWith_relu`.
3. **Theorem 5**: `multiLayer_causal_bound`
   proves the layer-wise residual recursion with the true forward causal weight product
   $\prod_{j = k}^{L - 2} \|\mathrm{vec}(W^{(j+1)})\|_1$, while `multiLayer_written_bound`
   establishes the written `\eqref{eq:multi_layer}` bound with a constant depending only on $L$
   and $R_{\max}$ using RIP column lower bounds; `multiLayer_p_quarter_decay` verifies the
   $p = 1/4$ decay rate; and `exists_multiLayer_nondegenerate_instance` provides a nontrivial
   depth-2 witness.

All declarations are proved under standard Lean axioms inside
`namespace Papers.arxiv_2112_04905`.

## Main declarations

- `Papers.arxiv_2112_04905.multiLayerDenseHidden`,
  `Papers.arxiv_2112_04905.multiLayerDenseOutput`,
  `Papers.arxiv_2112_04905.multiLayerPrunedHidden`,
  `Papers.arxiv_2112_04905.multiLayerPrunedOutput`,
  `Papers.arxiv_2112_04905.multiLayerResidual`,
  `Papers.arxiv_2112_04905.multiLayerResidual_one`.
- `Papers.arxiv_2112_04905.relu_colSum_sub_not_le_relu_sub`,
  `Papers.arxiv_2112_04905.matrixVecL1Norm_reluMatrix_sub_le`,
  `Papers.arxiv_2112_04905.vecL1Norm_colSum_reluMatrix_sub_le`.
- `Papers.arxiv_2112_04905.multiLayerErrorSumCausal`,
  `Papers.arxiv_2112_04905.multiLayerErrorSumWritten`,
  `Papers.arxiv_2112_04905.multiLayer_causal_bound`,
  `Papers.arxiv_2112_04905.multiLayer_written_bound`,
  `Papers.arxiv_2112_04905.multiLayer_p_quarter_decay`,
  `Papers.arxiv_2112_04905.exists_multiLayer_nondegenerate_instance`.

## Source correspondence

Corresponds to `i-SpaSP_l4dc2022.tex` (`arXiv:2112.04905v1`):
- Section 5 `\label{T:multi_layer}` and `\label{eq:multi_layer}` (lines 415–436):
  `multiLayerErrorSumCausal`, `multiLayerErrorSumWritten`, `multiLayer_causal_bound`,
  `multiLayer_written_bound`, `multiLayer_p_quarter_decay`.
- Appendix B.5 `\label{A:multi_layer}` (lines 1112–1176): `multiLayerDenseHidden`,
  `multiLayerDenseOutput`, `multiLayerPrunedHidden`, `multiLayerPrunedOutput`,
  `multiLayerResidual`, `relu_colSum_sub_not_le_relu_sub`, `vecL1Norm_colSum_reluMatrix_sub_le`.

## Formalization Notes

1. Appendix B.5 (line 1149, step `(ii)`): `‖μ(σ(U) - σ(U'))‖₁ ≤ ‖μ(σ(U - U'))‖₁` is false
   (`relu_colSum_sub_not_le_relu_sub`); the combined bound `‖μ(σ(A) - σ(B))‖₁ ≤ ‖vec(A - B)‖₁`
   holds directly via $1$-Lipschitzness of ReLU (`vecL1Norm_colSum_reluMatrix_sub_le`).
2. Theorem 5 (`\eqref{eq:multi_layer}`, line 423) and Appendix B.5 (lines 1167, 1172): the
   weight-product index is written as $\prod_{j=1}^{L-i} \|\mathrm{vec}(W^{(j)})\|_1$ instead of
   the forward causal product $\prod_{j=i+1}^{L-1} \|\mathrm{vec}(W^{(j)})\|_1$ (and omitted
   the propagation of prior-layer errors through $W^{(k+1)}$). Under the RIP hypotheses on
   hidden weights, both the exact causal bound (`multiLayer_causal_bound`) and the written
   product bound (`multiLayer_written_bound`) hold.
-/

public section

namespace Papers.arxiv_2112_04905

open Matrix
open PaperLib.Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Multi-layer ReLU forward pass and greedy layer-by-layer i-SpaSP -/

section MultiLayerArchitecture

variable {d_in d d_out B : Type*}

/-- Dense hidden representation $H^{(k)}$ at hidden layer $0 \le k < L$ of an $L$-hidden-layer
ReLU feed-forward network: $H^{(0)} = \sigma(W^{(0)} X)$ and
$H^{(k+1)} = \sigma(W^{(k+1)} H^{(k)})$. -/
def multiLayerDenseHidden [Fintype d_in] [Fintype d] {L : ℕ}
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ) :
    (k : ℕ) → k < L → Matrix d B ℝ
  | 0, _ => twoLayerHidden W0 X
  | k + 1, hk =>
      reluMatrix (Wh ⟨k, by omega⟩ * multiLayerDenseHidden W0 Wh X k (by omega))

@[simp]
lemma multiLayerDenseHidden_zero [Fintype d_in] [Fintype d] {L : ℕ}
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    (h0 : 0 < L) :
    multiLayerDenseHidden W0 Wh X 0 h0 = twoLayerHidden W0 X := by rfl

@[simp]
lemma multiLayerDenseHidden_succ [Fintype d_in] [Fintype d] {L : ℕ}
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    {k : ℕ} (hk : k + 1 < L) :
    multiLayerDenseHidden W0 Wh X (k + 1) hk =
      reluMatrix (Wh ⟨k, by omega⟩ * multiLayerDenseHidden W0 Wh X k (by omega)) := by rfl

/-- Every dense hidden representation matrix is entrywise nonnegative. -/
theorem multiLayerDenseHidden_nonneg [Fintype d_in] [Fintype d] {L : ℕ}
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    (k : ℕ) (hk : k < L) (i : d) (j : B) :
    0 ≤ multiLayerDenseHidden W0 Wh X k hk i j := by
  cases k with
  | zero => exact twoLayerHidden_nonneg W0 X i j
  | succ k => exact reluMatrix_nonneg _ i j

/-- Dense $L$-hidden-layer network output $H^{(L)} = W^{(L)} H^{(L - 1)}$ (no final ReLU). -/
def multiLayerDenseOutput [Fintype d_in] [Fintype d] {L : ℕ} (hL : 1 ≤ L)
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ)
    (X : Matrix d_in B ℝ) : Matrix d_out B ℝ :=
  WL * multiLayerDenseHidden W0 Wh X (L - 1) (by omega)

/-- Definitional unfolding of `multiLayerDenseOutput`. -/
lemma multiLayerDenseOutput_def [Fintype d_in] [Fintype d] {L : ℕ} (hL : 1 ≤ L)
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ)
    (X : Matrix d_in B ℝ) :
    multiLayerDenseOutput hL W0 Wh WL X =
      WL * multiLayerDenseHidden W0 Wh X (L - 1) (by omega) := by rfl

/-- At depth $L = 1$, `multiLayerDenseOutput` reduces to `twoLayerNet`. -/
theorem multiLayerDenseOutput_one [Fintype d_in] [Fintype d]
    (W0 : Matrix d d_in ℝ) (Wh : Fin (1 - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ)
    (X : Matrix d_in B ℝ) :
    multiLayerDenseOutput (le_refl 1) W0 Wh WL X = twoLayerNet W0 WL X := by
  rw [multiLayerDenseOutput_def, multiLayerDenseHidden_zero, twoLayerNet_def]

/-- Greedy layer-by-layer i-SpaSP pruned hidden representation $\tilde{H}^{(k)}$ at hidden layer
$0 \le k < L$ after $t$ pruning iterations per layer to sparsity $s$. -/
noncomputable def multiLayerPrunedHidden [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d]
    (t s : ℕ) {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ)
    (X : Matrix d_in B ℝ) : (k : ℕ) → k < L → Matrix d B ℝ
  | 0, _ => twoLayerHidden W0 X
  | k + 1, hk =>
      let Hprev := multiLayerPrunedHidden t s W0 Wh X k (by omega)
      let W := Wh ⟨k, by omega⟩
      reluMatrix (prunedLayerOutput W Hprev (iSpaSPActiveSet t s W Hprev))

@[simp]
lemma multiLayerPrunedHidden_zero [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d]
    (t s : ℕ) {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ)
    (X : Matrix d_in B ℝ) (h0 : 0 < L) :
    multiLayerPrunedHidden t s W0 Wh X 0 h0 = twoLayerHidden W0 X := by rfl

@[simp]
lemma multiLayerPrunedHidden_succ [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d]
    (t s : ℕ) {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ)
    (X : Matrix d_in B ℝ) {k : ℕ} (hk : k + 1 < L) :
    multiLayerPrunedHidden t s W0 Wh X (k + 1) hk =
      let Hprev := multiLayerPrunedHidden t s W0 Wh X k (by omega)
      let W := Wh ⟨k, by omega⟩
      reluMatrix (prunedLayerOutput W Hprev (iSpaSPActiveSet t s W Hprev)) := by rfl

/-- Every pruned hidden representation matrix is entrywise nonnegative. -/
theorem multiLayerPrunedHidden_nonneg [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d]
    (t s : ℕ) {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ)
    (X : Matrix d_in B ℝ) (k : ℕ) (hk : k < L) (i : d) (j : B) :
    0 ≤ multiLayerPrunedHidden t s W0 Wh X k hk i j := by
  cases k with
  | zero => exact twoLayerHidden_nonneg W0 X i j
  | succ k => exact reluMatrix_nonneg _ i j

/-- Pruned $L$-hidden-layer network output after greedy layer-by-layer i-SpaSP pruning. -/
noncomputable def multiLayerPrunedOutput [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B]
    [DecidableEq d] (t s : ℕ) {L : ℕ} (hL : 1 ≤ L) (W0 : Matrix d d_in ℝ)
    (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (X : Matrix d_in B ℝ) :
    Matrix d_out B ℝ :=
  let Hprev := multiLayerPrunedHidden t s W0 Wh X (L - 1) (by omega)
  prunedLayerOutput WL Hprev (iSpaSPActiveSet t s WL Hprev)

/-- Definitional unfolding of `multiLayerPrunedOutput`. -/
lemma multiLayerPrunedOutput_def [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B]
    [DecidableEq d] (t s : ℕ) {L : ℕ} (hL : 1 ≤ L) (W0 : Matrix d d_in ℝ)
    (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (X : Matrix d_in B ℝ) :
    multiLayerPrunedOutput t s hL W0 Wh WL X =
      prunedLayerOutput WL (multiLayerPrunedHidden t s W0 Wh X (L - 1) (by omega))
        (iSpaSPActiveSet t s WL (multiLayerPrunedHidden t s W0 Wh X (L - 1) (by omega))) := by rfl

/-- Multi-layer output residual $V^{(L)}_t = H^{(L)} - U^{(L)'}_t$ between the dense and
greedily pruned $L$-hidden-layer networks. -/
noncomputable def multiLayerResidual [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B]
    [DecidableEq d] (t s : ℕ) {L : ℕ} (hL : 1 ≤ L) (W0 : Matrix d d_in ℝ)
    (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (X : Matrix d_in B ℝ) :
    Matrix d_out B ℝ :=
  multiLayerDenseOutput hL W0 Wh WL X - multiLayerPrunedOutput t s hL W0 Wh WL X

/-- Definitional unfolding of `multiLayerResidual`. -/
lemma multiLayerResidual_def [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B]
    [DecidableEq d] (t s : ℕ) {L : ℕ} (hL : 1 ≤ L) (W0 : Matrix d d_in ℝ)
    (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (X : Matrix d_in B ℝ) :
    multiLayerResidual t s hL W0 Wh WL X =
      multiLayerDenseOutput hL W0 Wh WL X - multiLayerPrunedOutput t s hL W0 Wh WL X := by rfl

/-- At depth $L = 1$, `multiLayerResidual` reduces identically to two-layer `iSpaSPResidual`. -/
theorem multiLayerResidual_one [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B]
    [DecidableEq d] (t s : ℕ) (W0 : Matrix d d_in ℝ) (Wh : Fin (1 - 1) → Matrix d d ℝ)
    (WL : Matrix d_out d ℝ) (X : Matrix d_in B ℝ) :
    multiLayerResidual t s (le_refl 1) W0 Wh WL X =
      iSpaSPResidual t s WL (twoLayerHidden W0 X) := by
  rw [multiLayerResidual_def, multiLayerDenseOutput_def, multiLayerPrunedOutput_def,
    multiLayerDenseHidden_zero, multiLayerPrunedHidden_zero, iSpaSPResidual_def]

end MultiLayerArchitecture

/-! ### 2. Appendix B.5 ReLU counterexample and Lipschitz replacement -/

section ReluCounterexampleAndLipschitz

/-- Counterexample to step `(ii)` of Appendix B.5 (line 1149) of `arXiv:2112.04905v1`:
for $U = [0]$ and $U' = [1]$ in $\mathbb{R}^{1 \times 1}$,
$\|\mu(\sigma(U - U'))\|_1 = 0 < 1 = \|\mu(\sigma(U) - \sigma(U'))\|_1$. -/
theorem relu_colSum_sub_not_le_relu_sub :
    let U : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U' : Matrix (Fin 1) (Fin 1) ℝ := 1
    vecL1Norm (matrixColSum (reluMatrix (U - U'))) <
      vecL1Norm (matrixColSum (reluMatrix U - reluMatrix U')) := by
  dsimp only
  have hlhs_mat : reluMatrix ((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [reluMatrix_apply, NeuralNetwork.relu_eq_zero_of_nonpos]
  have hrhs_mat : reluMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) -
      reluMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [reluMatrix_apply, NeuralNetwork.relu_eq_self_of_nonneg]
  rw [hlhs_mat, hrhs_mat, matrixColSum_zero, vecL1Norm_zero, matrixColSum_neg, vecL1Norm_neg,
    vecL1Norm_def]
  simp [matrixColSum_apply]

/-- Even when $U = W H$ and $U' = W_{:, \mathcal{S}} H_{\mathcal{S}, :}$ arise from pruning a
two-layer ReLU hidden representation, step `(ii)` of Appendix B.5 fails ($0 < 1$). -/
theorem relu_colSum_sub_not_le_relu_sub_network :
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, 1]]
    let H : Matrix (Fin 2) (Fin 1) ℝ := twoLayerHidden 1 (Matrix.of ![![1], ![1]])
    let S : Finset (Fin 2) := {1}
    vecL1Norm (matrixColSum (reluMatrix (W * H - prunedLayerOutput W H S))) <
      vecL1Norm (matrixColSum (reluMatrix (W * H) - reluMatrix (prunedLayerOutput W H S))) := by
  dsimp only
  set W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, 1]]
  set H : Matrix (Fin 2) (Fin 1) ℝ := twoLayerHidden 1 (Matrix.of ![![1], ![1]])
  set S : Finset (Fin 2) := {1}
  have hH_eq : H = Matrix.of ![![1], ![1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, twoLayerHidden_apply, NeuralNetwork.relu_eq_self_of_nonneg]
  have hWH : W * H = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [hH_eq]
    simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hU' : prunedLayerOutput W H S = 1 := by
    rw [prunedLayerOutput_eq_mul_rowMask, hH_eq]
    ext i j
    fin_cases i
    fin_cases j
    simp [W, S, Matrix.mul_apply, rowMask_apply]
  rw [hWH, hU']
  exact relu_colSum_sub_not_le_relu_sub

/-- ReLU is $1$-Lipschitz in entrywise matrix $\ell_1$ norm:
$\|\mathrm{vec}(\sigma(A) - \sigma(B))\|_1 \le \|\mathrm{vec}(A - B)\|_1$. -/
theorem matrixVecL1Norm_reluMatrix_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    matrixVecL1Norm (reluMatrix A - reluMatrix B) ≤ matrixVecL1Norm (A - B) := by
  rw [matrixVecL1Norm_eq_sum, matrixVecL1Norm_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h := NeuralNetwork.lipschitzWith_relu.dist_le_mul (A i j) (B i j)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  simpa only [Matrix.sub_apply, reluMatrix_apply] using h

/-- Column-sum $\ell_1$ norm is bounded by entrywise $\ell_1$ norm:
$\|\mu(M)\|_1 \le \|\mathrm{vec}(M)\|_1$. -/
theorem vecL1Norm_matrixColSum_le_matrixVecL1Norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    vecL1Norm (matrixColSum M) ≤ matrixVecL1Norm M := by
  rw [vecL1Norm_def, matrixVecL1Norm_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [matrixColSum_apply]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Valid Lipschitz replacement for step `(ii)`–`(iii)` of Appendix B.5:
$\|\mu(\sigma(A) - \sigma(B))\|_1 \le \|\mathrm{vec}(A - B)\|_1$. -/
theorem vecL1Norm_colSum_reluMatrix_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    vecL1Norm (matrixColSum (reluMatrix A - reluMatrix B)) ≤ matrixVecL1Norm (A - B) :=
  (vecL1Norm_matrixColSum_le_matrixVecL1Norm (reluMatrix A - reluMatrix B)).trans
    (matrixVecL1Norm_reluMatrix_sub_le A B)

end ReluCounterexampleAndLipschitz

/-! ### 3. Norm helpers and Theorem 5 -/

section MultiLayerTheorem

/-- Hidden weight $\ell_1$ norm $\|\mathrm{vec}(W^{(j+1)})\|_1$ at index $j < L - 1$,
padded by $1$ for $j \ge L - 1$. -/
noncomputable def multiLayerHiddenWeightL1 {d : Type*} [Fintype d] {L : ℕ}
    (Wh : Fin (L - 1) → Matrix d d ℝ) (j : ℕ) : ℝ :=
  if hj : j < L - 1 then matrixVecL1Norm (Wh ⟨j, hj⟩) else 1

/-- Definitional unfolding of `multiLayerHiddenWeightL1`. -/
lemma multiLayerHiddenWeightL1_def {d : Type*} [Fintype d] {L : ℕ}
    (Wh : Fin (L - 1) → Matrix d d ℝ) (j : ℕ) :
    multiLayerHiddenWeightL1 Wh j =
      if hj : j < L - 1 then matrixVecL1Norm (Wh ⟨j, hj⟩) else 1 := by rfl

lemma multiLayerHiddenWeightL1_nonneg {d : Type*} [Fintype d] {L : ℕ}
    (Wh : Fin (L - 1) → Matrix d d ℝ) (j : ℕ) : 0 ≤ multiLayerHiddenWeightL1 Wh j := by
  rw [multiLayerHiddenWeightL1_def]
  split_ifs
  · exact matrixVecL1Norm_nonneg _
  · exact zero_le_one

lemma multiLayerHiddenWeightL1_eq_of_lt {d : Type*} [Fintype d] {L : ℕ}
    (Wh : Fin (L - 1) → Matrix d d ℝ) {j : ℕ} (hj : j < L - 1) :
    multiLayerHiddenWeightL1 Wh j = matrixVecL1Norm (Wh ⟨j, hj⟩) := by
  rw [multiLayerHiddenWeightL1_def]
  split_ifs
  rfl

/-- True forward causal multi-layer error sum (summing over $k = 0 \dots L - 1$, where layer
$i = k + 1$ propagates forward through $W^{(k+1)}, \dots, W^{(L-1)}$ and $W^{(L)}$). -/
noncomputable def multiLayerErrorSumCausal {d d_out : Type*} [Fintype d] [Fintype d_out]
    (L : ℕ) (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (p : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L,
    (14 + 7 / Real.sqrt s) ^ (L - k) *
      (‖WL‖ * ∏ j ∈ Finset.Ico k (L - 1), multiLayerHiddenWeightL1 Wh j) *
      (((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2)) *
        (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1))

/-- Definitional unfolding of `multiLayerErrorSumCausal`. -/
lemma multiLayerErrorSumCausal_def {d d_out : Type*} [Fintype d] [Fintype d_out]
    (L : ℕ) (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (p : ℝ) (s : ℕ) :
    multiLayerErrorSumCausal L Wh WL p s =
      ∑ k ∈ Finset.range L,
        (14 + 7 / Real.sqrt s) ^ (L - k) *
          (‖WL‖ * ∏ j ∈ Finset.Ico k (L - 1), multiLayerHiddenWeightL1 Wh j) *
          (((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2)) *
            (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) := by rfl

/-- Written multi-layer error sum from `\eqref{eq:multi_layer}` (line 423), using the prefix
weight product $\prod_{j=0}^{L - 2 - k} \|\mathrm{vec}(W^{(j+1)})\|_1$. -/
noncomputable def multiLayerErrorSumWritten {d d_out : Type*} [Fintype d] [Fintype d_out]
    (L : ℕ) (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (p : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L,
    (14 + 7 / Real.sqrt s) ^ (L - k) *
      (‖WL‖ * ∏ j ∈ Finset.range (L - 1 - k), multiLayerHiddenWeightL1 Wh j) *
      (((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2)) *
        (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1))

/-- Definitional unfolding of `multiLayerErrorSumWritten`. -/
lemma multiLayerErrorSumWritten_def {d d_out : Type*} [Fintype d] [Fintype d_out]
    (L : ℕ) (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) (p : ℝ) (s : ℕ) :
    multiLayerErrorSumWritten L Wh WL p s =
      ∑ k ∈ Finset.range L,
        (14 + 7 / Real.sqrt s) ^ (L - k) *
          (‖WL‖ * ∏ j ∈ Finset.range (L - 1 - k), multiLayerHiddenWeightL1 Wh j) *
          (((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2)) *
            (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) := by rfl

private lemma matrixVecL1Norm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (M : Matrix n p ℝ) :
    matrixVecL1Norm (A * M) ≤ matrixVecL1Norm A * matrixVecL1Norm M := by
  rw [matrixVecL1Norm_eq_sum, matrixVecL1Norm_eq_sum, matrixVecL1Norm_eq_sum]
  calc ∑ i : m, ∑ j : p, |(A * M) i j|
    _ ≤ ∑ i : m, ∑ j : p, ∑ z : n, |A i z| * |M z j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.mul_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun z _ ↦ (abs_mul (A i z) (M z j)).le)
    _ = ∑ i : m, ∑ z : n, |A i z| * ∑ j : p, |M z j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : m, ∑ z : n, |A i z| * (∑ z' : n, ∑ j : p, |M z' j|) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun z' ↦ ∑ j : p, |M z' j|)
          (fun z' _ ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (M z' x)) (Finset.mem_univ z)
    _ = (∑ i : m, ∑ z : n, |A i z|) * ∑ z : n, ∑ j : p, |M z j| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]

private lemma matrixVecL1Norm_rowMask_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (S : Finset m) (M : Matrix m n ℝ) :
    matrixVecL1Norm (rowMask S M) ≤ matrixVecL1Norm M := by
  rw [matrixVecL1Norm_eq_sum, matrixVecL1Norm_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [rowMask_apply]
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg]

private lemma matrixVecL1Norm_reluMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixVecL1Norm (reluMatrix A) ≤ matrixVecL1Norm A := by
  have h := matrixVecL1Norm_reluMatrix_sub_le A 0
  rwa [reluMatrix_zero, sub_zero, sub_zero] at h

private lemma matrixVecL1Norm_eq_vecL1Norm_matrixColSum_of_nonneg {m n : Type*}
    [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    matrixVecL1Norm M = vecL1Norm (matrixColSum M) := by
  rw [matrixVecL1Norm_eq_sum, vecL1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixColSum_apply, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hM i j)]
  exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hM i j)

private lemma frobenius_norm_sq' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hsum_nonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nonneg]
  norm_num

private lemma frobenius_norm_le_matrixVecL1Norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ≤ matrixVecL1Norm M := by
  have hsq : ‖M‖ ^ 2 = vecL2NormSq (matrixVec M) := by
    rw [frobenius_norm_sq', vecL2NormSq_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [matrixVec_apply]
  have hnorm : ‖M‖ = vecL2Norm (matrixVec M) := by
    refine (sq_eq_sq₀ (norm_nonneg M) (vecL2Norm_nonneg _)).mp ?_
    rw [sq_vecL2Norm, hsq]
  rw [hnorm, matrixVecL1Norm_def]
  exact vecL2Norm_le_vecL1Norm (matrixVec M)

private lemma frobenius_norm_mul_le_frobenius_mul_matrixVecL1Norm {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] (A : Matrix m n ℝ) (M : Matrix n p ℝ) :
    ‖A * M‖ ≤ ‖A‖ * matrixVecL1Norm M := by
  have hmul : ‖A * M‖ ≤ ‖A‖ * ‖M‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg M))).mp ?_
    rw [mul_pow, frobenius_norm_sq', frobenius_norm_sq', frobenius_norm_sq']
    have hentry : ∀ (i : m) (j : p),
        ((A * M) i j) ^ 2 ≤ (∑ z : n, A i z ^ 2) * (∑ z : n, M z j ^ 2) := by
      intro i j
      have hcs := abs_dotProduct_le_vecL2Norm_mul (fun z ↦ A i z) (fun z ↦ M z j)
      have hcs_sq : (dotProduct (fun z ↦ A i z) (fun z ↦ M z j)) ^ 2 ≤
          (vecL2Norm (fun z ↦ A i z) * vecL2Norm (fun z ↦ M z j)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [mul_pow, sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_def, vecL2NormSq_def] at hcs_sq
      simpa only [Matrix.mul_apply, dotProduct] using hcs_sq
    calc ∑ i : m, ∑ j : p, ((A * M) i j) ^ 2
      _ ≤ ∑ i : m, ∑ j : p, (∑ z : n, A i z ^ 2) * (∑ z : n, M z j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ∑ i : m, (∑ z : n, A i z ^ 2) * (∑ j : p, ∑ z : n, M z j ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : m, ∑ z : n, A i z ^ 2) * (∑ j : p, ∑ z : n, M z j ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ i : m, ∑ z : n, A i z ^ 2) * (∑ z : n, ∑ j : p, M z j ^ 2) :=
          congrArg ((∑ i : m, ∑ z : n, A i z ^ 2) * ·) Finset.sum_comm
  exact hmul.trans
    (mul_le_mul_of_nonneg_left (frobenius_norm_le_matrixVecL1Norm M) (norm_nonneg A))

private lemma exists_rowSparse_compressible_decomp {d B : Type*}
    [Fintype d] [Fintype B]
    {s : ℕ} {p r : ℝ} (hs : 1 ≤ s) (hp₀ : 0 < p) (hp₁ : p < 1)
    {H : Matrix d B ℝ} (hcomp : IsRowCompressible p r H) :
    ∃ Z E : Matrix d B ℝ,
      IsRowSparse s Z ∧ H = Z + E ∧
        vecL1Norm (matrixColSum E) ≤ r * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1) := by
  classical
  set D : Finset d := sparseSupport (bestSparseApprox s (matrixColSum H))
  refine ⟨rowMask D H, H - rowMask D H,
    isRowSparse_rowMask (card_sparseSupport_bestSparseApprox_le s (matrixColSum H)) H,
    (add_sub_cancel _ _).symm, ?_⟩
  rw [matrixColSum_sub, matrixColSum_rowMask, vecRestrict_sparseSupport_bestSparseApprox]
  exact vecL1Norm_sub_bestSparseApprox_le_of_isPowerLawCompressible hp₀ hp₁ (by omega : 0 < s)
    (isRowCompressible_iff.mp hcomp)

private noncomputable def denseColSumL2Bound {d_in d B : Type*}
    [Fintype d_in] [Fintype d] [Fintype B] {L : ℕ}
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, multiLayerHiddenWeightL1 Wh j) * matrixVecL1Norm (twoLayerHidden W0 X)

private lemma denseColSumL2Bound_nonneg {d_in d B : Type*}
    [Fintype d_in] [Fintype d] [Fintype B] {L : ℕ}
    (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ) (k : ℕ) :
    0 ≤ denseColSumL2Bound W0 Wh X k :=
  mul_nonneg (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)
    (matrixVecL1Norm_nonneg _)

private lemma vecL2Norm_colSum_multiLayerPrunedHidden_le {d_in d B : Type*}
    [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d]
    (t s : ℕ) {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ)
    (X : Matrix d_in B ℝ) :
    ∀ (k : ℕ) (hk : k < L),
      vecL2Norm (matrixColSum (multiLayerPrunedHidden t s W0 Wh X k hk)) ≤
        denseColSumL2Bound W0 Wh X k := by
  have hmat : ∀ (k : ℕ) (hk : k < L),
      matrixVecL1Norm (multiLayerPrunedHidden t s W0 Wh X k hk) ≤
        denseColSumL2Bound W0 Wh X k := by
    intro k
    induction k with
    | zero =>
        intro hk
        rw [multiLayerPrunedHidden_zero, denseColSumL2Bound, Finset.range_zero, Finset.prod_empty,
          one_mul]
    | succ k ih =>
        intro hk
        have hk_prev : k < L := by omega
        have hk_lt : k < L - 1 := by omega
        rw [multiLayerPrunedHidden_succ]
        dsimp only
        rw [prunedLayerOutput_eq_mul_rowMask]
        calc matrixVecL1Norm (reluMatrix (Wh ⟨k, hk_lt⟩ *
              rowMask (iSpaSPActiveSet t s (Wh ⟨k, hk_lt⟩)
                (multiLayerPrunedHidden t s W0 Wh X k hk_prev))
                (multiLayerPrunedHidden t s W0 Wh X k hk_prev)))
          _ ≤ matrixVecL1Norm (Wh ⟨k, hk_lt⟩ *
                rowMask (iSpaSPActiveSet t s (Wh ⟨k, hk_lt⟩)
                  (multiLayerPrunedHidden t s W0 Wh X k hk_prev))
                  (multiLayerPrunedHidden t s W0 Wh X k hk_prev)) :=
              matrixVecL1Norm_reluMatrix_le _
          _ ≤ matrixVecL1Norm (Wh ⟨k, hk_lt⟩) *
                matrixVecL1Norm (rowMask (iSpaSPActiveSet t s (Wh ⟨k, hk_lt⟩)
                  (multiLayerPrunedHidden t s W0 Wh X k hk_prev))
                  (multiLayerPrunedHidden t s W0 Wh X k hk_prev)) :=
              matrixVecL1Norm_mul_le _ _
          _ ≤ matrixVecL1Norm (Wh ⟨k, hk_lt⟩) *
                matrixVecL1Norm (multiLayerPrunedHidden t s W0 Wh X k hk_prev) :=
              mul_le_mul_of_nonneg_left
                (matrixVecL1Norm_rowMask_le _ _) (matrixVecL1Norm_nonneg _)
          _ ≤ matrixVecL1Norm (Wh ⟨k, hk_lt⟩) * denseColSumL2Bound W0 Wh X k :=
              mul_le_mul_of_nonneg_left (ih hk_prev) (matrixVecL1Norm_nonneg _)
          _ = denseColSumL2Bound W0 Wh X (k + 1) := by
              rw [denseColSumL2Bound, denseColSumL2Bound, Finset.prod_range_succ,
                multiLayerHiddenWeightL1_eq_of_lt Wh hk_lt]
              ring
  intro k hk
  exact ((vecL2Norm_le_vecL1Norm _).trans (vecL1Norm_matrixColSum_le_matrixVecL1Norm _)).trans
    (hmat k hk)

private lemma sqrt_nat_pow_eq_rpow (n m : ℕ) :
    (Real.sqrt n) ^ m = (n : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  ring_nf

private lemma sub_rowMask_nonneg {d B : Type*} [DecidableEq d]
    (S : Finset d) {H : Matrix d B ℝ} (hH : ∀ i j, 0 ≤ H i j) (i : d) (j : B) :
    0 ≤ (H - rowMask S H) i j := by
  simp only [Matrix.sub_apply, rowMask_apply]
  by_cases hi : i ∈ S <;> simp [hi, hH i j]

private lemma iSpaSP_layer_colSum_bound {m d B : Type*}
    [Fintype m] [Fintype d] [Fintype B] [DecidableEq d]
    (t : ℕ) {s : ℕ} (hs : 1 ≤ s) {p r Rmax C_col : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W : Matrix m d ℝ} {H Hp : Matrix d B ℝ}
    (hRIP : SatisfiesRIPAssumption s W) (hcomp : IsRowCompressible p r H)
    (hr : r ≤ Rmax) (hcol : vecL2Norm (matrixColSum Hp) ≤ C_col) :
    vecL2Norm (matrixColSum (Hp - rowMask (iSpaSPActiveSet t s W Hp) Hp)) ≤
      (0.444 : ℝ) ^ t * C_col +
        (14 + 7 / Real.sqrt s) *
          (Rmax * ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) + matrixVecL1Norm (H - Hp)) := by
  have hden : 0 < 1 / p - 1 := by rw [sub_pos, one_lt_div hp₀]; exact hp₁
  have htail_nonneg : 0 ≤ (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) hden.le
  obtain ⟨Z, E, hZ, hH, hE⟩ := exists_rowSparse_compressible_decomp hs hp₀ hp₁ hcomp
  have hHp_eq : Hp = Z + (E - (H - Hp)) := by rw [hH]; abel
  have hhid := (iSpaSP_hidden_res_bound t hs hRIP hZ hHp_eq).2
  have hE_diff : vecL1Norm (matrixColSum (E - (H - Hp))) ≤
      Rmax * ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) + matrixVecL1Norm (H - Hp) := by
    rw [matrixColSum_sub, sub_eq_add_neg]
    have htri := (vecL1Norm_add_le (matrixColSum E) (-matrixColSum (H - Hp))).trans_eq
      (by rw [vecL1Norm_neg])
    rw [mul_div_assoc] at hE
    exact htri.trans (add_le_add (hE.trans (mul_le_mul_of_nonneg_right hr htail_nonneg))
      (vecL1Norm_matrixColSum_le_matrixVecL1Norm (H - Hp)))
  exact hhid.trans (add_le_add
    (mul_le_mul_of_nonneg_left hcol (by positivity))
    (mul_le_mul_of_nonneg_left hE_diff (by positivity)))

private noncomputable def hiddenMainSum {d : Type*} [Fintype d] {L : ℕ}
    (Wh : Fin (L - 1) → Matrix d d ℝ) (s : ℕ) (p Rmax : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k,
    ((15 / 14 : ℝ) ^ (k - 1 - m)) *
      (∏ j ∈ Finset.Ico m k, multiLayerHiddenWeightL1 Wh j) *
      (Real.sqrt (Fintype.card d)) ^ (k - m) *
      (14 + 7 / Real.sqrt s) ^ (k - m) *
      (Rmax * ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)))

private noncomputable def hiddenTailSum {d_in d B : Type*} [Fintype d_in] [Fintype d] [Fintype B]
    {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    (s k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k,
    ((15 / 14 : ℝ) ^ (k - 1 - m)) *
      (∏ j ∈ Finset.Ico m k, multiLayerHiddenWeightL1 Wh j) *
      (Real.sqrt (Fintype.card d)) ^ (k - m) *
      (14 + 7 / Real.sqrt s) ^ (k - 1 - m) * denseColSumL2Bound W0 Wh X m

private lemma hiddenTailSum_nonneg {d_in d B : Type*} [Fintype d_in] [Fintype d] [Fintype B]
    {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    (s k : ℕ) : 0 ≤ hiddenTailSum W0 Wh X s k :=
  Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
      (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j))
      (pow_nonneg (Real.sqrt_nonneg _) _)) (pow_nonneg (by positivity) _))
      (denseColSumL2Bound_nonneg W0 Wh X m)

private lemma hiddenMainSum_succ {d : Type*} [Fintype d] {L : ℕ}
    (Wh : Fin (L - 1) → Matrix d d ℝ) (s : ℕ) (p Rmax : ℝ) {k : ℕ} (hk : k < L - 1) :
    hiddenMainSum Wh s p Rmax (k + 1) =
      matrixVecL1Norm (Wh ⟨k, hk⟩) *
        ((15 / 14 : ℝ) * (Real.sqrt (Fintype.card d) * (14 + 7 / Real.sqrt s)) *
            hiddenMainSum Wh s p Rmax k +
          Real.sqrt (Fintype.card d) * (14 + 7 / Real.sqrt s) *
            (Rmax * ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)))) := by
  have hW : matrixVecL1Norm (Wh ⟨k, hk⟩) = multiLayerHiddenWeightL1 Wh k :=
    (multiLayerHiddenWeightL1_eq_of_lt Wh hk).symm
  rw [hiddenMainSum, Finset.sum_range_succ, mul_add, hiddenMainSum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have h15 : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
    have hkm : k + 1 - m = (k - m) + 1 := by omega
    rw [h15, hkm, pow_succ, pow_succ, pow_succ, Finset.prod_Ico_succ_top (by omega : m ≤ k), hW]
    ring
  · have h15 : k + 1 - 1 - k = 0 := by omega
    have hkk : k + 1 - k = 1 := by omega
    simp only [h15, hkk, pow_zero, pow_one, one_mul, Finset.prod_Ico_succ_top (le_refl k),
      Finset.Ico_self, Finset.prod_empty, hW]
    ring

private lemma hiddenTailSum_succ {d_in d B : Type*} [Fintype d_in] [Fintype d] [Fintype B]
    {L : ℕ} (W0 : Matrix d d_in ℝ) (Wh : Fin (L - 1) → Matrix d d ℝ) (X : Matrix d_in B ℝ)
    (s : ℕ) {k : ℕ} (hk : k < L - 1) :
    hiddenTailSum W0 Wh X s (k + 1) =
      matrixVecL1Norm (Wh ⟨k, hk⟩) *
        ((15 / 14 : ℝ) * (Real.sqrt (Fintype.card d) * (14 + 7 / Real.sqrt s)) *
            hiddenTailSum W0 Wh X s k +
          Real.sqrt (Fintype.card d) * denseColSumL2Bound W0 Wh X k) := by
  have hW : matrixVecL1Norm (Wh ⟨k, hk⟩) = multiLayerHiddenWeightL1 Wh k :=
    (multiLayerHiddenWeightL1_eq_of_lt Wh hk).symm
  rw [hiddenTailSum, Finset.sum_range_succ, mul_add, hiddenTailSum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have h15 : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
    have hkm : k + 1 - m = (k - m) + 1 := by omega
    rw [h15, hkm, pow_succ, pow_succ, pow_succ, Finset.prod_Ico_succ_top (by omega : m ≤ k), hW]
    ring
  · have h15 : k + 1 - 1 - k = 0 := by omega
    have hkk : k + 1 - k = 1 := by omega
    simp only [h15, hkk, pow_zero, pow_one, one_mul, Finset.prod_Ico_succ_top (le_refl k),
      Finset.Ico_self, Finset.prod_empty, hW]
    ring

private lemma multiLayer_hidden_error_induction {d_in d B : Type*}
    [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d] [Nonempty d]
    (t : ℕ) {L s : ℕ} (hs : 1 ≤ s) {p Rmax : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W0 : Matrix d d_in ℝ} {Wh : Fin (L - 1) → Matrix d d ℝ} {X : Matrix d_in B ℝ}
    {R : ℕ → ℝ} (hRIP_h : ∀ j : Fin (L - 1), SatisfiesRIPAssumption s (Wh j))
    (hcomp : ∀ (k : ℕ) (hk : k < L),
      IsRowCompressible p (R k) (multiLayerDenseHidden W0 Wh X k hk))
    (hR : ∀ k : ℕ, k < L → R k ≤ Rmax) :
    ∀ (k : ℕ) (hk : k < L),
      matrixVecL1Norm (multiLayerDenseHidden W0 Wh X k hk -
          multiLayerPrunedHidden t s W0 Wh X k hk) ≤
        hiddenMainSum Wh s p Rmax k + (0.444 : ℝ) ^ t * hiddenTailSum W0 Wh X s k := by
  set α : ℝ := 14 + 7 / Real.sqrt s
  set tailRate : ℝ := (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)
  have hα_ge : 14 ≤ α := by
    have : 0 ≤ 7 / Real.sqrt s := by positivity
    linarith
  have hd_ge : (1 : ℝ) ≤ Real.sqrt (Fintype.card d) := by
    have hcard : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hcard
  have hc1_le : 1 + Real.sqrt (Fintype.card d) * α ≤
      (15 / 14 : ℝ) * (Real.sqrt (Fintype.card d) * α) := by
    have h14 : 14 ≤ Real.sqrt (Fintype.card d) * α := by nlinarith
    linarith
  intro k
  induction k with
  | zero =>
      intro hk
      rw [multiLayerDenseHidden_zero, multiLayerPrunedHidden_zero, sub_self, matrixVecL1Norm_zero,
        hiddenMainSum, hiddenTailSum]
      simp
  | succ k ih =>
      intro hk1
      have hk : k < L := by omega
      have hk_lt : k < L - 1 := by omega
      set W := Wh ⟨k, hk_lt⟩
      set H_k := multiLayerDenseHidden W0 Wh X k hk
      set Hp_k := multiLayerPrunedHidden t s W0 Wh X k hk
      set Δ_k := H_k - Hp_k
      set S_k := iSpaSPActiveSet t s W Hp_k
      have hstep_mat : matrixVecL1Norm (multiLayerDenseHidden W0 Wh X (k + 1) hk1 -
            multiLayerPrunedHidden t s W0 Wh X (k + 1) hk1) ≤
          matrixVecL1Norm W *
            (matrixVecL1Norm Δ_k + matrixVecL1Norm (Hp_k - rowMask S_k Hp_k)) := by
        rw [multiLayerDenseHidden_succ, multiLayerPrunedHidden_succ]
        dsimp only
        rw [prunedLayerOutput_eq_mul_rowMask, mul_add]
        have hlip := matrixVecL1Norm_reluMatrix_sub_le (W * H_k) (W * rowMask S_k Hp_k)
        have hsplit : W * H_k - W * rowMask S_k Hp_k =
            W * Δ_k + W * (Hp_k - rowMask S_k Hp_k) := by
          rw [← Matrix.mul_add, show Δ_k + (Hp_k - rowMask S_k Hp_k) = H_k - rowMask S_k Hp_k
            from sub_add_sub_cancel _ _ _, Matrix.mul_sub]
        rw [hsplit] at hlip
        exact hlip.trans ((matrixVecL1Norm_add_le _ _).trans
          (add_le_add (matrixVecL1Norm_mul_le _ _) (matrixVecL1Norm_mul_le _ _)))
      have hres_l2 := iSpaSP_layer_colSum_bound t hs hp₀ hp₁ (hRIP_h ⟨k, hk_lt⟩) (hcomp k hk)
        (hR k hk) (vecL2Norm_colSum_multiLayerPrunedHidden_le t s W0 Wh X k hk)
      have htail_mat : matrixVecL1Norm (Hp_k - rowMask S_k Hp_k) ≤
          Real.sqrt (Fintype.card d) * ((0.444 : ℝ) ^ t * denseColSumL2Bound W0 Wh X k +
            α * (Rmax * tailRate + matrixVecL1Norm Δ_k)) := by
        rw [matrixVecL1Norm_eq_vecL1Norm_matrixColSum_of_nonneg
          (sub_rowMask_nonneg S_k (multiLayerPrunedHidden_nonneg t s W0 Wh X k hk))]
        exact (vecL1Norm_le_sqrt_card_mul_vecL2Norm _).trans
          (mul_le_mul_of_nonneg_left hres_l2 (Real.sqrt_nonneg _))
      have hstep3 : (1 + Real.sqrt (Fintype.card d) * α) * matrixVecL1Norm Δ_k ≤
          (15 / 14 : ℝ) * (Real.sqrt (Fintype.card d) * α) *
            (hiddenMainSum Wh s p Rmax k + (0.444 : ℝ) ^ t * hiddenTailSum W0 Wh X s k) :=
        (mul_le_mul_of_nonneg_right hc1_le (matrixVecL1Norm_nonneg Δ_k)).trans
          (mul_le_mul_of_nonneg_left (ih hk) (by positivity))
      have hstep4 : matrixVecL1Norm Δ_k + matrixVecL1Norm (Hp_k - rowMask S_k Hp_k) ≤
          ((15 / 14 : ℝ) * (Real.sqrt (Fintype.card d) * α) * hiddenMainSum Wh s p Rmax k +
            Real.sqrt (Fintype.card d) * α * (Rmax * tailRate)) +
          (0.444 : ℝ) ^ t * ((15 / 14 : ℝ) * (Real.sqrt (Fintype.card d) * α) *
            hiddenTailSum W0 Wh X s k +
            Real.sqrt (Fintype.card d) * denseColSumL2Bound W0 Wh X k) := by
        linarith
      calc matrixVecL1Norm (multiLayerDenseHidden W0 Wh X (k + 1) hk1 -
            multiLayerPrunedHidden t s W0 Wh X (k + 1) hk1)
        _ ≤ matrixVecL1Norm W *
              (matrixVecL1Norm Δ_k + matrixVecL1Norm (Hp_k - rowMask S_k Hp_k)) := hstep_mat
        _ ≤ matrixVecL1Norm W * _ :=
            mul_le_mul_of_nonneg_left hstep4 (matrixVecL1Norm_nonneg W)
        _ = hiddenMainSum Wh s p Rmax (k + 1) +
              (0.444 : ℝ) ^ t * hiddenTailSum W0 Wh X s (k + 1) := by
            rw [hiddenMainSum_succ Wh s p Rmax hk_lt, hiddenTailSum_succ W0 Wh X s hk_lt]
            ring

private lemma multiLayerDenseHidden_eq_zero_of_R_zero {d_in d B : Type*}
    [Fintype d_in] [Fintype d] [Fintype B]
    {L : ℕ} {p : ℝ} {W0 : Matrix d d_in ℝ} {Wh : Fin (L - 1) → Matrix d d ℝ}
    {X : Matrix d_in B ℝ}
    (hcomp : ∀ (k : ℕ) (hk : k < L),
      IsRowCompressible p 0 (multiLayerDenseHidden W0 Wh X k hk)) :
    ∀ (k : ℕ) (hk : k < L), multiLayerDenseHidden W0 Wh X k hk = 0 := by
  intro k hk
  have hcol : matrixColSum (multiLayerDenseHidden W0 Wh X k hk) = 0 :=
    (isRowCompressible_iff.mp (hcomp k hk)).eq_zero_of_zero
  ext i j
  have hi : ∑ j' : B, multiLayerDenseHidden W0 Wh X k hk i j' = 0 := by
    simpa only [matrixColSum_apply, Pi.zero_apply] using congr_fun hcol i
  have hle : multiLayerDenseHidden W0 Wh X k hk i j ≤
      ∑ j' : B, multiLayerDenseHidden W0 Wh X k hk i j' :=
    Finset.single_le_sum
      (fun j' _ ↦ multiLayerDenseHidden_nonneg W0 Wh X k hk i j') (Finset.mem_univ j)
  exact le_antisymm (hle.trans_eq hi) (multiLayerDenseHidden_nonneg W0 Wh X k hk i j)

private lemma multiLayerPrunedHidden_eq_zero_of_zero {d_in d B : Type*}
    [Fintype d_in] [Fintype d] [Fintype B] [DecidableEq d]
    (t s : ℕ) {L : ℕ} {W0 : Matrix d d_in ℝ} {Wh : Fin (L - 1) → Matrix d d ℝ}
    {X : Matrix d_in B ℝ} (h0 : ∀ hk : 0 < L, multiLayerDenseHidden W0 Wh X 0 hk = 0) :
    ∀ (k : ℕ) (hk : k < L), multiLayerPrunedHidden t s W0 Wh X k hk = 0 := by
  intro k
  induction k with
  | zero => intro hk; rw [multiLayerPrunedHidden_zero]; exact h0 hk
  | succ k ih =>
      intro hk
      rw [multiLayerPrunedHidden_succ]
      dsimp only
      rw [ih (by omega), prunedLayerOutput_eq_mul_rowMask, rowMask_zero, Matrix.mul_zero,
        reluMatrix_zero]

private lemma frobenius_norm_pos_of_rip {m d : Type*} [Fintype m] [Fintype d] [Nonempty d]
    {s : ℕ} (hs : 1 ≤ s) {W : Matrix m d ℝ} (hRIP : SatisfiesRIPAssumption s W) :
    Real.sqrt (9 / 10 : ℝ) ≤ ‖W‖ := by
  rcases satisfiesRIPAssumption_iff.mp hRIP with ⟨δ, hδ, hW⟩
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hcol := (hW.col_vecL2NormSq_bounds (by omega : 0 < 4 * s) i₀).1
  have hsq_le : vecL2NormSq (W.col i₀) ≤ ‖W‖ ^ 2 := by
    rw [vecL2NormSq_def, frobenius_norm_sq']
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.col_apply]
    exact Finset.single_le_sum (f := fun j : d ↦ W i j ^ 2)
      (fun j _ ↦ sq_nonneg (W i j)) (Finset.mem_univ i₀)
  have hsqrt := Real.sqrt_le_sqrt (by linarith : (9 / 10 : ℝ) ≤ ‖W‖ ^ 2)
  rwa [Real.sqrt_sq (norm_nonneg W)] at hsqrt

private lemma matrixVecL1Norm_ge_of_rip {m d : Type*} [Fintype m] [Fintype d] [Nonempty d]
    {s : ℕ} (hs : 1 ≤ s) {W : Matrix m d ℝ} (hRIP : SatisfiesRIPAssumption s W) :
    Real.sqrt (9 / 10 : ℝ) ≤ matrixVecL1Norm W := by
  rcases satisfiesRIPAssumption_iff.mp hRIP with ⟨δ, hδ, hW⟩
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hcol := (hW.col_vecL2NormSq_bounds (by omega : 0 < 4 * s) i₀).1
  have h910 : Real.sqrt (9 / 10 : ℝ) ≤ vecL2Norm (W.col i₀) := by
    rw [vecL2Norm_def]
    exact Real.sqrt_le_sqrt (by linarith)
  have hl1 : vecL1Norm (W.col i₀) ≤ matrixVecL1Norm W := by
    rw [vecL1Norm_def, matrixVecL1Norm_eq_sum, Finset.sum_comm]
    refine Finset.single_le_sum (f := fun j : d ↦ ∑ i : m, |W i j|)
      (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (W i j)) (Finset.mem_univ i₀)
  exact h910.trans ((vecL2Norm_le_vecL1Norm _).trans hl1)

private lemma multiLayerErrorSumCausal_nonneg {d d_out : Type*} [Fintype d] [Fintype d_out]
    {L s : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) :
    0 ≤ multiLayerErrorSumCausal L Wh WL p s := by
  rw [multiLayerErrorSumCausal_def]
  have hden : 0 < 1 / p - 1 := by rw [sub_pos, one_lt_div hp₀]; exact hp₁
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (mul_nonneg (norm_nonneg WL)
      (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg s) _)) hden.le)

private lemma multiLayerErrorSumWritten_nonneg {d d_out : Type*} [Fintype d] [Fintype d_out]
    {L s : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (Wh : Fin (L - 1) → Matrix d d ℝ) (WL : Matrix d_out d ℝ) :
    0 ≤ multiLayerErrorSumWritten L Wh WL p s := by
  rw [multiLayerErrorSumWritten_def]
  have hden : 0 < 1 / p - 1 := by rw [sub_pos, one_lt_div hp₀]; exact hp₁
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (mul_nonneg (norm_nonneg WL)
      (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg s) _)) hden.le)

/-- **Theorem 5 (`\label{T:multi_layer}`, exact causal weight-product version)**:
For an $L$-hidden-layer ReLU network (`1 ≤ L`) pruned greedily layer-by-layer by i-SpaSP to
sparsity `1 ≤ s`, if all weights $W^{(1)}, \dots, W^{(L)}$ satisfy Assumption `\ref{assm:rip}`
and every dense hidden layer $H^{(k)}$ ($0 \le k < L$) is $p$-row-compressible (`0 < p < 1`)
with magnitude $R_k \le R_{\max}$, then for sufficiently large iteration count $t \ge T_0$,
$$\|V^{(L)}_t\|_F \le 2 \left(\frac{15}{14}\right)^{L - 1} R_{\max} \cdot
  \mathrm{multiLayerErrorSumCausal}(L, W_{\mathrm{hid}}, W^{(L)}, p, s).$$ -/
theorem multiLayer_causal_bound {d_in d d_out B : Type*}
    [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B] [DecidableEq d]
    {L s : ℕ} (hL : 1 ≤ L) (hs : 1 ≤ s) {p Rmax : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W0 : Matrix d d_in ℝ} {Wh : Fin (L - 1) → Matrix d d ℝ} {WL : Matrix d_out d ℝ}
    {X : Matrix d_in B ℝ} {R : ℕ → ℝ}
    (hRIP_h : ∀ j : Fin (L - 1), SatisfiesRIPAssumption s (Wh j))
    (hRIP_L : SatisfiesRIPAssumption s WL)
    (hcomp : ∀ (k : ℕ) (hk : k < L),
      IsRowCompressible p (R k) (multiLayerDenseHidden W0 Wh X k hk))
    (hR : ∀ k : ℕ, k < L → R k ≤ Rmax) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖multiLayerResidual t s hL W0 Wh WL X‖ ≤
        2 * ((15 / 14 : ℝ) ^ (L - 1)) * Rmax *
          multiLayerErrorSumCausal L Wh WL p s := by
  have hRmax_nonneg : 0 ≤ Rmax :=
    ((isRowCompressible_iff.mp (hcomp 0 hL)).nonneg).trans (hR 0 hL)
  have hsum_nonneg : 0 ≤ multiLayerErrorSumCausal L Wh WL p s :=
    multiLayerErrorSumCausal_nonneg hp₀ hp₁ Wh WL
  have hrhs_nonneg : 0 ≤ 2 * ((15 / 14 : ℝ) ^ (L - 1)) * Rmax *
      multiLayerErrorSumCausal L Wh WL p s := by positivity
  by_cases hd : IsEmpty d
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hres_zero : multiLayerResidual t s hL W0 Wh WL X = 0 := by
      rw [multiLayerResidual_def, multiLayerDenseOutput_def, multiLayerPrunedOutput_def,
        prunedLayerOutput_eq_mul_rowMask]
      ext i j
      simp [Matrix.mul_apply]
    rw [hres_zero, norm_zero]
    exact hrhs_nonneg
  have : Nonempty d := not_isEmpty_iff.mp hd
  rcases eq_or_lt_of_le hRmax_nonneg with hRmax0 | hRmax_pos
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hR0 : ∀ k (hk : k < L), IsRowCompressible p 0 (multiLayerDenseHidden W0 Wh X k hk) := by
      intro k hk
      have hk0 : R k = 0 := le_antisymm ((hR k hk).trans hRmax0.symm.le)
        ((isRowCompressible_iff.mp (hcomp k hk)).nonneg)
      simpa only [hk0] using hcomp k hk
    have hD0 := multiLayerDenseHidden_eq_zero_of_R_zero hR0
    have hP0 := multiLayerPrunedHidden_eq_zero_of_zero t s (fun hk ↦ hD0 0 hk)
    have hres0 : multiLayerResidual t s hL W0 Wh WL X = 0 := by
      rw [multiLayerResidual_def, multiLayerDenseOutput_def, multiLayerPrunedOutput_def,
        prunedLayerOutput_eq_mul_rowMask, hD0 (L - 1) (by omega), hP0 (L - 1) (by omega),
        rowMask_zero, Matrix.mul_zero, sub_self]
    rw [hres0, norm_zero]
    exact hrhs_nonneg
  set α : ℝ := 14 + 7 / Real.sqrt s
  set tailRate : ℝ := (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)
  have hα_ge : 14 ≤ α := by
    have : 0 ≤ 7 / Real.sqrt s := by positivity
    linarith
  have hden : 0 < 1 / p - 1 := by rw [sub_pos, one_lt_div hp₀]; exact hp₁
  have htail_nonneg : 0 ≤ tailRate :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) hden.le
  set K_out : ℝ := ‖WL‖ * ((15 / 14 : ℝ) * α * hiddenTailSum W0 Wh X s (L - 1) +
    denseColSumL2Bound W0 Wh X (L - 1))
  have hK_out_nonneg : 0 ≤ K_out := mul_nonneg (norm_nonneg WL)
    (add_nonneg (mul_nonneg (by positivity) (hiddenTailSum_nonneg W0 Wh X s (L - 1)))
      (denseColSumL2Bound_nonneg W0 Wh X _))
  set M_out : ℝ := ((15 / 14 : ℝ) ^ (L - 1)) * Rmax * multiLayerErrorSumCausal L Wh WL p s
  have hbound_all : ∀ t : ℕ, ‖multiLayerResidual t s hL W0 Wh WL X‖ ≤
      M_out + (0.444 : ℝ) ^ t * K_out := by
    intro t
    have hkL : L - 1 < L := by omega
    set H_L := multiLayerDenseHidden W0 Wh X (L - 1) hkL
    set Hp_L := multiLayerPrunedHidden t s W0 Wh X (L - 1) hkL
    set Δ_L := H_L - Hp_L
    set S_L := iSpaSPActiveSet t s WL Hp_L
    have hres_split : multiLayerResidual t s hL W0 Wh WL X =
        WL * Δ_L + WL * (Hp_L - rowMask S_L Hp_L) := by
      rw [multiLayerResidual_def, multiLayerDenseOutput_def, multiLayerPrunedOutput_def,
        prunedLayerOutput_eq_mul_rowMask, ← Matrix.mul_sub, ← Matrix.mul_add]
      congr 1
      dsimp only [Δ_L, H_L, Hp_L]
      abel
    have hnorm_res : ‖multiLayerResidual t s hL W0 Wh WL X‖ ≤
        ‖WL‖ * matrixVecL1Norm Δ_L +
          ‖WL‖ * vecL2Norm (matrixColSum (Hp_L - rowMask S_L Hp_L)) := by
      rw [hres_split]
      exact (norm_add_le _ _).trans (add_le_add
        (frobenius_norm_mul_le_frobenius_mul_matrixVecL1Norm WL Δ_L)
        (frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum WL
          (sub_rowMask_nonneg S_L (multiLayerPrunedHidden_nonneg t s W0 Wh X (L - 1) hkL))))
    have hhid_last := iSpaSP_layer_colSum_bound t hs hp₀ hp₁ hRIP_L (hcomp (L - 1) hkL)
      (hR (L - 1) hkL) (vecL2Norm_colSum_multiLayerPrunedHidden_le t s W0 Wh X (L - 1) hkL)
    have hind := multiLayer_hidden_error_induction t hs hp₀ hp₁ hRIP_h hcomp hR (L - 1) hkL
    have h1a : 1 + α ≤ (15 / 14 : ℝ) * α := by linarith
    have hM_le : ‖WL‖ * ((15 / 14 : ℝ) * α * hiddenMainSum Wh s p Rmax (L - 1) +
          α * (Rmax * tailRate)) ≤ M_out := by
      have hrange_eq : Finset.range L = Finset.range ((L - 1) + 1) := by
        rw [Nat.sub_add_cancel hL]
      have hM_out_split : M_out =
          (∑ m ∈ Finset.range (L - 1),
            (15 / 14 : ℝ) ^ (L - 1) * Rmax *
              (α ^ (L - m) *
                (‖WL‖ * ∏ j ∈ Finset.Ico m (L - 1), multiLayerHiddenWeightL1 Wh j) *
                ((Fintype.card d : ℝ) ^ (((L - 1 - m : ℕ) : ℝ) / 2) * tailRate))) +
          (15 / 14 : ℝ) ^ (L - 1) * Rmax *
            (α ^ (L - (L - 1)) *
              (‖WL‖ * ∏ j ∈ Finset.Ico (L - 1) (L - 1), multiLayerHiddenWeightL1 Wh j) *
              ((Fintype.card d : ℝ) ^ (((L - 1 - (L - 1) : ℕ) : ℝ) / 2) * tailRate)) := by
        dsimp only [M_out, α, tailRate]
        rw [multiLayerErrorSumCausal_def]
        simp only [mul_div_assoc]
        rw [hrange_eq, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      rw [hM_out_split, mul_add]
      refine add_le_add ?_ ?_
      · rw [hiddenMainSum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have h15_exp : (15 / 14 : ℝ) * (15 / 14 : ℝ) ^ (L - 1 - 1 - m) ≤
            (15 / 14 : ℝ) ^ (L - 1) := by
          rw [mul_comm, ← pow_succ, show L - 1 - 1 - m + 1 = L - 1 - m by omega]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hLm : L - m = (L - 1 - m) + 1 := by omega
        set Tm : ℝ := Rmax * (α ^ (L - m) *
          (‖WL‖ * ∏ j ∈ Finset.Ico m (L - 1), multiLayerHiddenWeightL1 Wh j) *
          ((Fintype.card d : ℝ) ^ (((L - 1 - m : ℕ) : ℝ) / 2) * tailRate))
        have hTm : 0 ≤ Tm :=
          mul_nonneg hRmax_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
            (mul_nonneg (norm_nonneg WL)
              (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) htail_nonneg))
        calc ‖WL‖ * ((15 / 14 : ℝ) * α *
              (((15 / 14 : ℝ) ^ (L - 1 - 1 - m)) *
                (∏ j ∈ Finset.Ico m (L - 1), multiLayerHiddenWeightL1 Wh j) *
                (Real.sqrt (Fintype.card d)) ^ (L - 1 - m) * α ^ (L - 1 - m) *
                (Rmax * tailRate)))
          _ = ((15 / 14 : ℝ) * (15 / 14 : ℝ) ^ (L - 1 - 1 - m)) * Tm := by
              dsimp only [Tm]; rw [hLm, pow_succ, ← sqrt_nat_pow_eq_rpow]; ring
          _ ≤ (15 / 14 : ℝ) ^ (L - 1) * Tm := mul_le_mul_of_nonneg_right h15_exp hTm
          _ = (15 / 14 : ℝ) ^ (L - 1) * Rmax * (α ^ (L - m) *
                (‖WL‖ * ∏ j ∈ Finset.Ico m (L - 1), multiLayerHiddenWeightL1 Wh j) *
                ((Fintype.card d : ℝ) ^ (((L - 1 - m : ℕ) : ℝ) / 2) * tailRate)) := by
              dsimp only [Tm]; ring
      · have h1 : (1 : ℝ) ≤ (15 / 14 : ℝ) ^ (L - 1) := one_le_pow₀ (by norm_num)
        rw [show L - (L - 1) = 1 by omega, show L - 1 - (L - 1) = 0 by omega, pow_one,
          Finset.Ico_self, Finset.prod_empty, mul_one, Nat.cast_zero, zero_div, Real.rpow_zero,
          one_mul]
        calc ‖WL‖ * (α * (Rmax * tailRate))
          _ = 1 * (Rmax * (α * ‖WL‖ * tailRate)) := by ring
          _ ≤ (15 / 14 : ℝ) ^ (L - 1) * (Rmax * (α * ‖WL‖ * tailRate)) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hRmax_nonneg
                (mul_nonneg (mul_nonneg (by linarith) (norm_nonneg WL)) htail_nonneg))
          _ = _ := by ring
    calc ‖multiLayerResidual t s hL W0 Wh WL X‖
      _ ≤ ‖WL‖ * matrixVecL1Norm Δ_L +
            ‖WL‖ * ((0.444 : ℝ) ^ t * denseColSumL2Bound W0 Wh X (L - 1) +
              α * (Rmax * tailRate + matrixVecL1Norm Δ_L)) :=
          hnorm_res.trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhid_last (norm_nonneg WL)))
      _ = ‖WL‖ * ((1 + α) * matrixVecL1Norm Δ_L + α * (Rmax * tailRate) +
            (0.444 : ℝ) ^ t * denseColSumL2Bound W0 Wh X (L - 1)) := by ring
      _ ≤ ‖WL‖ * ((15 / 14 : ℝ) * α * (hiddenMainSum Wh s p Rmax (L - 1) +
              (0.444 : ℝ) ^ t * hiddenTailSum W0 Wh X s (L - 1)) +
            α * (Rmax * tailRate) + (0.444 : ℝ) ^ t * denseColSumL2Bound W0 Wh X (L - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg WL)
          have hΔ_part : (1 + α) * matrixVecL1Norm Δ_L ≤
              (15 / 14 : ℝ) * α * (hiddenMainSum Wh s p Rmax (L - 1) +
                (0.444 : ℝ) ^ t * hiddenTailSum W0 Wh X s (L - 1)) :=
            (mul_le_mul_of_nonneg_right h1a (matrixVecL1Norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hind (by positivity))
          linarith
      _ = ‖WL‖ * ((15 / 14 : ℝ) * α * hiddenMainSum Wh s p Rmax (L - 1) + α * (Rmax * tailRate)) +
            (0.444 : ℝ) ^ t * K_out := by dsimp only [K_out]; ring
      _ ≤ M_out + (0.444 : ℝ) ^ t * K_out := add_le_add hM_le le_rfl
  have hM_pos : 0 < M_out := by
    have hWL_pos : 0 < ‖WL‖ :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (frobenius_norm_pos_of_rip hs hRIP_L)
    have htail_pos : 0 < tailRate :=
      div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hden
    have hterm_pos : 0 < (14 + 7 / Real.sqrt s) ^ (L - (L - 1)) *
        (‖WL‖ * ∏ j ∈ Finset.Ico (L - 1) (L - 1), multiLayerHiddenWeightL1 Wh j) *
        ((Fintype.card d : ℝ) ^ (((L - 1 - (L - 1) : ℕ) : ℝ) / 2) *
          ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1))) := by
      rw [show L - (L - 1) = 1 by omega, show L - 1 - (L - 1) = 0 by omega, pow_one,
        Finset.Ico_self, Finset.prod_empty, mul_one, Nat.cast_zero, zero_div, Real.rpow_zero,
        one_mul]
      exact mul_pos (mul_pos (by linarith) hWL_pos) htail_pos
    have hsum_pos : 0 < multiLayerErrorSumCausal L Wh WL p s := by
      rw [multiLayerErrorSumCausal_def]
      simp only [mul_div_assoc]
      refine hterm_pos.trans_le (Finset.single_le_sum
        (f := fun k ↦ (14 + 7 / Real.sqrt s) ^ (L - k) *
          (‖WL‖ * ∏ j ∈ Finset.Ico k (L - 1), multiLayerHiddenWeightL1 Wh j) *
          ((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2) *
            ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)))) (fun k _ ↦ ?_)
        (Finset.mem_range.mpr (by omega : L - 1 < L)))
      exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (mul_nonneg (norm_nonneg WL)
          (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) htail_nonneg)
    exact mul_pos (mul_pos (pow_pos (by norm_num) _) hRmax_pos) hsum_pos
  rcases eq_or_lt_of_le hK_out_nonneg with hK0 | hK_pos
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hbt := hbound_all t
    rw [← hK0, mul_zero, add_zero] at hbt
    linarith
  · obtain ⟨T₀, hT₀⟩ :=
      exists_pow_lt_of_lt_one (div_pos hM_pos hK_pos) (by norm_num : (0.444 : ℝ) < 1)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have hpow : (0.444 : ℝ) ^ t ≤ (0.444 : ℝ) ^ T₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have htail_le : (0.444 : ℝ) ^ t * K_out ≤ M_out :=
      (mul_le_mul_of_nonneg_right hpow hK_out_nonneg).trans
        ((mul_le_mul_of_nonneg_right hT₀.le hK_out_nonneg).trans_eq
          (div_mul_cancel₀ M_out hK_pos.ne'))
    have hbt := hbound_all t
    dsimp only [M_out] at hbt htail_le
    linarith

private lemma geom_sum_one_tenth_le (L : ℕ) :
    ∑ k ∈ Finset.range L, (1 / 10 : ℝ) ^ k ≤ 10 / 9 := by
  have hgeom : (∑ k ∈ Finset.range L, (1 / 10 : ℝ) ^ k) =
      (1 - (1 / 10 : ℝ) ^ L) / (1 - 1 / 10) := by
    induction L with
    | zero => norm_num
    | succ L ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hgeom, show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num]
  have hpow_nonneg : 0 ≤ (1 / 10 : ℝ) ^ L := by positivity
  calc (1 - (1 / 10 : ℝ) ^ L) / (9 / 10 : ℝ)
    _ ≤ 1 / (9 / 10 : ℝ) := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    _ = 10 / 9 := by norm_num

private lemma prod_range_const_le {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ}
    (hf : ∀ j < k, c ≤ f j) :
    c ^ k ≤ ∏ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul (ih fun j hj ↦ hf j (by omega)) (hf k (Nat.lt_succ_self k)) hc
        (Finset.prod_nonneg fun j hj ↦
          hc.trans (hf j (by rw [Finset.mem_range] at hj; omega)))

/-- Under Assumption `\ref{assm:rip}` on hidden weight matrices $W^{(1)}, \dots, W^{(L-1)}$
(with `1 ≤ L`, `1 ≤ s`, `0 < p < 1`), the true causal error sum is bounded by `10 / 9` (and
hence `(10 / 9) ^ L`) times the written `\eqref{eq:multi_layer}` error sum. -/
theorem multiLayerErrorSumCausal_le_written {d d_out : Type*} [Fintype d] [Fintype d_out]
    {L s : ℕ} (hL : 1 ≤ L) (hs : 1 ≤ s) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {Wh : Fin (L - 1) → Matrix d d ℝ} (WL : Matrix d_out d ℝ)
    (hRIP_h : ∀ j : Fin (L - 1), SatisfiesRIPAssumption s (Wh j)) :
    multiLayerErrorSumCausal L Wh WL p s ≤
      (10 / 9 : ℝ) * multiLayerErrorSumWritten L Wh WL p s := by
  by_cases hd : IsEmpty d
  · have hsum_nonneg := multiLayerErrorSumWritten_nonneg (L := L) (s := s) hp₀ hp₁ Wh WL
    have hWL0 : ‖WL‖ = 0 := by
      have heq : WL = 0 := by ext i j; exact (hd.false j).elim
      rw [heq, norm_zero]
    have hc0 : multiLayerErrorSumCausal L Wh WL p s = 0 := by
      rw [multiLayerErrorSumCausal_def]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hWL0]
    rw [hc0]
    exact mul_nonneg (by norm_num) hsum_nonneg
  have : Nonempty d := not_isEmpty_iff.mp hd
  set α : ℝ := 14 + 7 / Real.sqrt s
  set tailRate : ℝ := (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)
  have hα_ge : 14 ≤ α := le_add_of_nonneg_right (by positivity)
  have hd_ge : (1 : ℝ) ≤ Real.sqrt (Fintype.card d) := by
    have hcard : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hcard
  have hden : 0 < 1 / p - 1 := by rw [sub_pos, one_lt_div hp₀]; exact hp₁
  have htail_nonneg : 0 ≤ tailRate :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) hden.le
  set T₀_w : ℝ := α ^ L * (‖WL‖ * ∏ j ∈ Finset.range (L - 1), multiLayerHiddenWeightL1 Wh j) *
    ((Fintype.card d : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 2) * tailRate)
  have hT₀_nonneg : 0 ≤ T₀_w := mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
    (mul_nonneg (norm_nonneg WL)
      (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) htail_nonneg)
  have hT₀_le : T₀_w ≤ multiLayerErrorSumWritten L Wh WL p s := by
    rw [multiLayerErrorSumWritten_def]
    simp only [mul_div_assoc]
    have hT₀_eq : T₀_w = (14 + 7 / Real.sqrt s) ^ (L - 0) *
        (‖WL‖ * ∏ j ∈ Finset.range (L - 1 - 0), multiLayerHiddenWeightL1 Wh j) *
        ((Fintype.card d : ℝ) ^ (((L - 1 - 0 : ℕ) : ℝ) / 2) *
          ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1))) := by
      simp [T₀_w, α, tailRate]
    rw [hT₀_eq]
    refine Finset.single_le_sum (f := fun k ↦ (14 + 7 / Real.sqrt s) ^ (L - k) *
        (‖WL‖ * ∏ j ∈ Finset.range (L - 1 - k), multiLayerHiddenWeightL1 Wh j) *
        ((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2) *
          ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)))) (fun k _ ↦ ?_) (Finset.mem_range.mpr hL)
    exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
      (mul_nonneg (norm_nonneg WL)
        (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) htail_nonneg)
  have hw_ge : ∀ j < L - 1, Real.sqrt (9 / 10 : ℝ) ≤ multiLayerHiddenWeightL1 Wh j := by
    intro j hj
    rw [multiLayerHiddenWeightL1_eq_of_lt Wh hj]
    exact matrixVecL1Norm_ge_of_rip hs (hRIP_h ⟨j, hj⟩)
  have h10_le : (10 : ℝ) ≤ 14 * Real.sqrt (9 / 10 : ℝ) := by
    refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hterm_le : ∀ k ∈ Finset.range L,
      (α ^ (L - k) * (‖WL‖ * ∏ j ∈ Finset.Ico k (L - 1), multiLayerHiddenWeightL1 Wh j) *
        ((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2) * tailRate)) ≤
      (1 / 10 : ℝ) ^ k * T₀_w := by
    intro k hk
    rw [Finset.mem_range] at hk
    set Tc : ℝ := α ^ (L - k) *
      (‖WL‖ * ∏ j ∈ Finset.Ico k (L - 1), multiLayerHiddenWeightL1 Wh j) *
      ((Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2) * tailRate)
    have hprod_split : (∏ j ∈ Finset.range (L - 1), multiLayerHiddenWeightL1 Wh j) =
        (∏ j ∈ Finset.range k, multiLayerHiddenWeightL1 Wh j) *
          (∏ j ∈ Finset.Ico k (L - 1), multiLayerHiddenWeightL1 Wh j) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.prod_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ L - 1)]
    have hprod_pref := prod_range_const_le (k := k) (Real.sqrt_nonneg (9 / 10 : ℝ))
      fun j hj ↦ hw_ge j (by omega)
    have hd_split : (Fintype.card d : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 2) =
        (Real.sqrt (Fintype.card d)) ^ k *
          (Fintype.card d : ℝ) ^ (((L - 1 - k : ℕ) : ℝ) / 2) := by
      rw [← sqrt_nat_pow_eq_rpow, ← sqrt_nat_pow_eq_rpow, ← pow_add,
        Nat.add_sub_of_le (by omega : k ≤ L - 1)]
    have hTc_nonneg : 0 ≤ Tc := mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg (norm_nonneg WL)
        (Finset.prod_nonneg fun j _ ↦ multiLayerHiddenWeightL1_nonneg Wh j)))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) htail_nonneg)
    have hstep1 : (10 : ℝ) ^ k ≤ α ^ k * (∏ j ∈ Finset.range k, multiLayerHiddenWeightL1 Wh j) *
        (Real.sqrt (Fintype.card d)) ^ k := by
      calc (10 : ℝ) ^ k
        _ ≤ (14 * Real.sqrt (9 / 10 : ℝ)) ^ k := pow_le_pow_left₀ (by norm_num) h10_le k
        _ = 14 ^ k * (Real.sqrt (9 / 10 : ℝ)) ^ k * 1 := by rw [mul_pow, mul_one]
        _ ≤ α ^ k * (∏ j ∈ Finset.range k, multiLayerHiddenWeightL1 Wh j) *
              (Real.sqrt (Fintype.card d)) ^ k :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) hα_ge k) hprod_pref
              (by positivity) (by positivity)) (one_le_pow₀ hd_ge) zero_le_one
              (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun _ _ ↦ multiLayerHiddenWeightL1_nonneg Wh _))
    have hT₀_eq : T₀_w = (α ^ k * (∏ j ∈ Finset.range k, multiLayerHiddenWeightL1 Wh j) *
        (Real.sqrt (Fintype.card d)) ^ k) * Tc := by
      dsimp only [T₀_w, Tc]
      rw [show α ^ L = α ^ k * α ^ (L - k) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
        hprod_split, hd_split]
      ring
    have h10k : (10 : ℝ) ^ k * Tc ≤ T₀_w := hT₀_eq ▸ mul_le_mul_of_nonneg_right hstep1 hTc_nonneg
    have h10_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
    calc Tc = ((1 / 10 : ℝ) ^ k) * ((10 : ℝ) ^ k * Tc) := by
          rw [one_div, inv_pow, inv_mul_cancel_left₀ h10_pos.ne']
      _ ≤ (1 / 10 : ℝ) ^ k * T₀_w := mul_le_mul_of_nonneg_left h10k (by positivity)
  calc multiLayerErrorSumCausal L Wh WL p s
    _ ≤ ∑ k ∈ Finset.range L, (1 / 10 : ℝ) ^ k * T₀_w := by
        rw [multiLayerErrorSumCausal_def]
        simp only [mul_div_assoc]
        exact Finset.sum_le_sum hterm_le
    _ = (∑ k ∈ Finset.range L, (1 / 10 : ℝ) ^ k) * T₀_w := (Finset.sum_mul _ _ _).symm
    _ ≤ (10 / 9 : ℝ) * multiLayerErrorSumWritten L Wh WL p s :=
        mul_le_mul (geom_sum_one_tenth_le L) hT₀_le hT₀_nonneg (by norm_num)

/-- **Theorem 5 (`\label{T:multi_layer}`, `\eqref{eq:multi_layer}` written product version)**:
Under the hypotheses of `multiLayer_causal_bound`, for $t \ge T_0$, the multi-layer output
residual is bounded by $C(L, R_{\max}) \cdot \mathrm{multiLayerErrorSumWritten}(L,
W_{\mathrm{hid}}, W^{(L)}, p, s)$ with explicit constant $C(L, R_{\max}) = 2 (15/14)^{L - 1}
(10/9)^L R_{\max}$ independent of $s, d, W^{(0)}, W_{\mathrm{hid}}, W^{(L)}, X$. -/
theorem multiLayer_written_bound {d_in d d_out B : Type*}
    [Fintype d_in] [Fintype d] [Fintype d_out] [Fintype B] [DecidableEq d]
    {L s : ℕ} (hL : 1 ≤ L) (hs : 1 ≤ s) {p Rmax : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W0 : Matrix d d_in ℝ} {Wh : Fin (L - 1) → Matrix d d ℝ} {WL : Matrix d_out d ℝ}
    {X : Matrix d_in B ℝ} {R : ℕ → ℝ}
    (hRIP_h : ∀ j : Fin (L - 1), SatisfiesRIPAssumption s (Wh j))
    (hRIP_L : SatisfiesRIPAssumption s WL)
    (hcomp : ∀ (k : ℕ) (hk : k < L),
      IsRowCompressible p (R k) (multiLayerDenseHidden W0 Wh X k hk))
    (hR : ∀ k : ℕ, k < L → R k ≤ Rmax) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖multiLayerResidual t s hL W0 Wh WL X‖ ≤
        2 * ((15 / 14 : ℝ) ^ (L - 1)) * ((10 / 9 : ℝ) ^ L) * Rmax *
          multiLayerErrorSumWritten L Wh WL p s := by
  obtain ⟨T₀, hT₀⟩ := multiLayer_causal_bound hL hs hp₀ hp₁ hRIP_h hRIP_L hcomp hR
  have hcw := multiLayerErrorSumCausal_le_written hL hs hp₀ hp₁ WL hRIP_h
  have hRmax_nonneg : 0 ≤ Rmax :=
    ((isRowCompressible_iff.mp (hcomp 0 hL)).nonneg).trans (hR 0 hL)
  have hpow_le : (10 / 9 : ℝ) ≤ (10 / 9 : ℝ) ^ L := le_self_pow₀ (by norm_num) (by omega)
  have hsum_nonneg := multiLayerErrorSumWritten_nonneg (L := L) (s := s) hp₀ hp₁ Wh WL
  refine ⟨T₀, fun t ht ↦ (hT₀ t ht).trans ?_⟩
  calc 2 * (15 / 14 : ℝ) ^ (L - 1) * Rmax * multiLayerErrorSumCausal L Wh WL p s
    _ ≤ 2 * (15 / 14 : ℝ) ^ (L - 1) * Rmax *
          ((10 / 9 : ℝ) * multiLayerErrorSumWritten L Wh WL p s) :=
        mul_le_mul_of_nonneg_left hcw (by positivity)
    _ ≤ 2 * (15 / 14 : ℝ) ^ (L - 1) * Rmax *
          ((10 / 9 : ℝ) ^ L * multiLayerErrorSumWritten L Wh WL p s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hsum_nonneg) (by positivity)
    _ = 2 * (15 / 14 : ℝ) ^ (L - 1) * (10 / 9 : ℝ) ^ L * Rmax *
          multiLayerErrorSumWritten L Wh WL p s := by ring

/-- When $p = 1 / 4$ and $d = c \cdot s$ (`0 ≤ c`, `0 < s`), the compressibility factor in
`\eqref{eq:multi_layer}` simplifies to $\frac{1}{3} c^{(L - i)/2} s^{(L - i)/2 - 3}$. -/
theorem multiLayer_p_quarter_decay {d : Type*} [Fintype d]
    (L i : ℕ) {s : ℕ} (hs : 0 < s) {c : ℝ} (hc : 0 ≤ c)
    (hd : (Fintype.card d : ℝ) = c * s) :
    ((Fintype.card d : ℝ) ^ (((L - i : ℕ) : ℝ) / 2) *
        (s : ℝ) ^ (1 - 1 / (1 / 4 : ℝ))) / (1 / (1 / 4 : ℝ) - 1) =
      (1 / 3 : ℝ) * c ^ (((L - i : ℕ) : ℝ) / 2) *
        (s : ℝ) ^ (((L - i : ℕ) : ℝ) / 2 - 3) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [show (1 - 1 / (1 / 4 : ℝ)) = (-3 : ℝ) by norm_num,
    show (1 / (1 / 4 : ℝ) - 1) = (3 : ℝ) by norm_num, hd, Real.mul_rpow hc hs_pos.le]
  have hadd : (s : ℝ) ^ (((L - i : ℕ) : ℝ) / 2) * (s : ℝ) ^ (-3 : ℝ) =
      (s : ℝ) ^ (((L - i : ℕ) : ℝ) / 2 - 3) := by
    rw [← Real.rpow_add hs_pos, sub_eq_add_neg]
  calc (c ^ (((L - i : ℕ) : ℝ) / 2) * (s : ℝ) ^ (((L - i : ℕ) : ℝ) / 2) *
        (s : ℝ) ^ (-3 : ℝ)) / 3
    _ = (1 / 3 : ℝ) * c ^ (((L - i : ℕ) : ℝ) / 2) *
          ((s : ℝ) ^ (((L - i : ℕ) : ℝ) / 2) * (s : ℝ) ^ (-3 : ℝ)) := by ring
    _ = (1 / 3 : ℝ) * c ^ (((L - i : ℕ) : ℝ) / 2) *
          (s : ℝ) ^ (((L - i : ℕ) : ℝ) / 2 - 3) := by rw [hadd]

/-- Concrete non-degenerate depth-$2$ witness (`d = Fin 4`, `B = Fin 2`, `W0 = 1`, `Wh 0 = 1`,
`WL = 1`, `s = 2`, `p = 1 / 2`, `R = 2`) simultaneously satisfying all hypotheses of Theorem 5
with `X ≠ 0`, `H^{(0)} ≠ 0`, `H^{(1)} ≠ 0`, `WL ≠ 0`, and non-zero dense output. -/
theorem exists_multiLayer_nondegenerate_instance :
    ∃ (W0 : Matrix (Fin 4) (Fin 4) ℝ)
      (Wh : Fin (2 - 1) → Matrix (Fin 4) (Fin 4) ℝ)
      (WL : Matrix (Fin 4) (Fin 4) ℝ)
      (X : Matrix (Fin 4) (Fin 2) ℝ)
      (R : ℕ → ℝ),
      (∀ j : Fin (2 - 1), SatisfiesRIPAssumption 2 (Wh j)) ∧
      SatisfiesRIPAssumption 2 WL ∧
      (∀ (k : ℕ) (hk : k < 2),
        IsRowCompressible (1 / 2) (R k) (multiLayerDenseHidden W0 Wh X k hk)) ∧
      (∀ k : ℕ, k < 2 → R k ≤ 2) ∧
      X ≠ 0 ∧
      multiLayerDenseHidden W0 Wh X 0 (by omega) ≠ 0 ∧
      multiLayerDenseHidden W0 Wh X 1 (by omega) ≠ 0 ∧
      WL ≠ 0 ∧
      multiLayerDenseOutput (by omega : 1 ≤ 2) W0 Wh WL X ≠ 0 := by
  let W0 : Matrix (Fin 4) (Fin 4) ℝ := 1
  let Wh : Fin (2 - 1) → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
  let WL : Matrix (Fin 4) (Fin 4) ℝ := 1
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of ![![(1 : ℝ), 1], ![1 / 4, 1 / 4], ![1 / 16, 1 / 16], ![1 / 32, 1 / 32]]
  let R : ℕ → ℝ := fun _ ↦ 2
  have hX_nonneg : ∀ i j, 0 ≤ X i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [X]
  have hrelu_X : reluMatrix X = X := by
    ext i j
    rw [reluMatrix_apply, NeuralNetwork.relu_eq_self_of_nonneg (hX_nonneg i j)]
  have hH0_eq : multiLayerDenseHidden W0 Wh X 0 (by omega) = X := by
    rw [multiLayerDenseHidden_zero, twoLayerHidden_def, Matrix.one_mul, hrelu_X]
  have hH1_eq : multiLayerDenseHidden W0 Wh X 1 (by omega) = X := by
    rw [multiLayerDenseHidden_succ, hH0_eq, Matrix.one_mul, hrelu_X]
  have hcol_X : matrixColSum X = ![2, 1 / 2, 1 / 8, 1 / 16] := by
    ext i; fin_cases i <;> norm_num [matrixColSum_apply, X]
  have hcomp_X : IsRowCompressible (1 / 2) 2 X := by
    rw [isRowCompressible_iff, isPowerLawCompressible_iff, hcol_X]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    simp only [Fintype.card_fin] at hk
    have hbound : ∀ (S : Finset (Fin 4)) (b : ℝ), 0 ≤ b → S.card ≤ k →
        (∀ i ∉ S, |(![2, (1 / 2 : ℝ), 1 / 8, 1 / 16] : Fin 4 → ℝ) i| ≤ b) →
        b ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) →
        TauCeti.decreasingRearrangement
          (fun j : Fin 4 ↦ |(![2, (1 / 2 : ℝ), 1 / 8, 1 / 16] : Fin 4 → ℝ) j|) k ≤
          2 / ((k + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) :=
      fun S b hb₀ hS hi hb ↦
        (TauCeti.decreasingRearrangement_le_of_card_le hb₀ hS hi).trans hb
    interval_cases k
    · exact hbound ∅ 2 (by norm_num) (by simp)
        (fun i _ ↦ by fin_cases i <;> norm_num) (by norm_num)
    · exact hbound {0} (1 / 2) (by norm_num) (by simp)
        (fun i hi ↦ by fin_cases i <;> simp_all <;> norm_num) (by norm_num)
    · exact hbound {0, 1} (1 / 8) (by norm_num) (by decide)
        (fun i hi ↦ by fin_cases i <;> simp_all; norm_num) (by norm_num)
    · exact hbound {0, 1, 2} (1 / 16) (by norm_num) (by decide)
        (fun i hi ↦ by fin_cases i <;> simp_all) (by norm_num)
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    norm_num [X] at h00
  have hWL_ne : WL ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    norm_num [WL] at h00
  have hout_eq : multiLayerDenseOutput (by omega : 1 ≤ 2) W0 Wh WL X = X := by
    rw [multiLayerDenseOutput_def, hH1_eq, Matrix.one_mul]
  refine ⟨W0, Wh, WL, X, R,
    fun _ ↦ satisfiesRIPAssumption_of_isOrthonormalCols Matrix.isOrthonormalCols_one 2,
    satisfiesRIPAssumption_of_isOrthonormalCols Matrix.isOrthonormalCols_one 2,
    fun k hk ↦ ?_, fun _ _ ↦ le_rfl, hX_ne, ?_, ?_, hWL_ne, ?_⟩
  · interval_cases k
    · simpa only [R, hH0_eq] using hcomp_X
    · simpa only [R, hH1_eq] using hcomp_X
  · rwa [hH0_eq]
  · rwa [hH1_eq]
  · rwa [hout_eq]

end MultiLayerTheorem

end Papers.arxiv_2112_04905
