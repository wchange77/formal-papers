module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Moran Baruch, Pradip Bose,
   Alper Buyuktosunoglu, Nir Drucker, Subhankar Pal, Tomer Pelleg, Kanthi Sarpatwar, Hayim
   Shaul, Omri Soceanu, Roman Vaculin, "Efficient Pruning for Machine Learning Under Homomorphic
   Encryption", arXiv:2207.03384 (v1), https://arxiv.org/abs/2207.03384, DOI:
   https://doi.org/10.1007/978-3-031-51482-1_11. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2207_03384.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Single-Layer and Multi-Layer Network Permutations and Hamming Clustering Bounds

Formalizes Section 4.2 (`main.tex:504-528`), Figure 4 (`main.tex:402-409`), Figure 5
(`main.tex:489-494`), and Figure 6 (`main.tex:496-502`) of *Efficient Pruning for Machine Learning
Under Homomorphic Encryption* (`arXiv:2207.03384v1`, Aharoni et al., 2022).

## Main definitions

- `permuteMatrix`: row/column weight matrix permutation `P_σ * W * P_τᵀ` (`main.tex:506-518`).
- `permuteNet`: coordinated neuron permutation of an `L`-layer `FCNetwork` (`main.tex:520-528`).
- `oddLayerPerm`, `evenLayerPerm`: bipartite odd/even layer permutation passes (`main.tex:524-526`).
- `rowSupport`: binary support row vectors for Hamming-distance clustering (`main.tex:517`).

## Main results

- `card_matrixPermutations`: exhaustive single-layer permutation space has size `M! * N!`
  (`main.tex:510`).
- `evalLayer_permuteMatrix`, `evalNet_permuteNet`: exact functional equivalence of permuted
  single-layer and multi-layer FC networks under plaintext input/output permutations `P_in` and
  `P_out` (`main.tex:414, 508, 520-528`).
- `mseLoss_permuteNet`: exact preservation of autoencoder MSE reconstruction loss
  (`main.tex:528, 601`).
- `tandem_fromCols_rowPermute`: permuting layer `B` neurons acts identically to row-permuting the
  concatenated matrix `[W_{AB} | W_{BC}ᵀ]` (`main.tex:523-524`).
- `permuteNet_odd_even_eq`: alternating odd and even passes decouple adjacent layers and compose
  to any full multi-layer permutation (`main.tex:524-526`).
- `activeTilesInRowBlock_le_centroid_add_hammingDist`: quantitative upper bound linking balanced
  Hamming-distance row clustering to zero-tile maximization (`main.tex:512-518`).
-/

public section

namespace Papers.arxiv_2207_03384

open scoped Matrix

/-! ### Exhaustive Search Space Cardinality (`main.tex:510`) -/

/-- The exhaustive search space of row and column permutations of an `M × N` weight matrix has
exact cardinality `M! * N!` (`main.tex:510`). -/
theorem card_matrixPermutations (M N : ℕ) :
    Fintype.card (Equiv.Perm (Fin M) × Equiv.Perm (Fin N)) = M.factorial * N.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- The exhaustive search space of multi-layer neuron permutations across layer widths `dims` has
cardinality `∏ k, (dims k)!`. -/
theorem card_networkPermutations {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    Fintype.card (∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) =
      ∏ k : Fin (L + 1), (dims k).factorial := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.card_perm, Fintype.card_fin]

/-! ### Single-Layer Weight Matrix Permutation (`main.tex:506-518`) -/

/-- Permute rows of `W` by `σ` and columns of `W` by `τ` using permutation matrices
`P_σ * W * P_τᵀ` (`main.tex:506-518`). -/
def permuteMatrix {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R) :
    Matrix (Fin M) (Fin N) R :=
  σ.permMatrix R * W * (τ.permMatrix R)ᵀ

/-- Left-multiplication by a permutation matrix permutes rows: `(σ.permMatrix R * W) i j =
W (σ i) j`. -/
theorem permMatrix_mul_apply {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (W : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    (σ.permMatrix R * W) i j = W (σ i) j := by
  have h := congr_fun (Matrix.permMatrix_mulVec σ (v := fun k => W k j)) i
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Function.comp_apply] using h

/-- Right-multiplication by a transposed permutation matrix permutes columns:
`(W * (τ.permMatrix R)ᵀ) i j = W i (τ j)`. -/
theorem mul_transpose_permMatrix_apply {R : Type*} [CommRing R] {M N : ℕ}
    (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    (W * (τ.permMatrix R)ᵀ) i j = W i (τ j) := by
  have h := congr_fun (Matrix.vecMul_permMatrix τ⁻¹ (v := fun k => W i k)) j
  rw [Matrix.transpose_permMatrix]
  simpa only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Function.comp_apply,
    Equiv.Perm.inv_def, Equiv.symm_symm] using h

/-- Entrywise formula for `permuteMatrix`: `(permuteMatrix σ τ W) i j = W (σ i) (τ j)`. -/
theorem permuteMatrix_apply {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R)
    (i : Fin M) (j : Fin N) :
    permuteMatrix σ τ W i j = W (σ i) (τ j) := by
  unfold permuteMatrix
  rw [mul_transpose_permMatrix_apply, permMatrix_mul_apply]

/-- Identity permutations leave `W` unchanged. -/
@[simp] theorem permuteMatrix_one {R : Type*} [CommRing R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) :
    permuteMatrix 1 1 W = W := by
  ext i j
  rw [permuteMatrix_apply]
  rfl

/-- Composition law for matrix permutations. -/
theorem permuteMatrix_comp {R : Type*} [CommRing R] {M N : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin M)) (τ₁ τ₂ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R) :
    permuteMatrix σ₂ τ₂ (permuteMatrix σ₁ τ₁ W) = permuteMatrix (σ₁ * σ₂) (τ₁ * τ₂) W := by
  ext i j
  simp only [permuteMatrix_apply, Equiv.Perm.mul_apply]

/-- Transposing a permuted matrix swaps row and column permutations (`main.tex:516`). -/
theorem permuteMatrix_transpose {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R) :
    (permuteMatrix σ τ W)ᵀ = permuteMatrix τ σ Wᵀ := by
  ext i j
  rw [Matrix.transpose_apply, permuteMatrix_apply, permuteMatrix_apply, Matrix.transpose_apply]

/-- Orthogonality of permutation matrices: `(σ.permMatrix R)ᵀ * σ.permMatrix R = 1`. -/
private lemma transpose_permMatrix_mul_self {R : Type*} [CommRing R] {M : ℕ}
    (σ : Equiv.Perm (Fin M)) :
    (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Orthogonality of permutation matrices (right inverse):
`σ.permMatrix R * (σ.permMatrix R)ᵀ = 1`. -/
private lemma permMatrix_mul_transpose_self {R : Type*} [CommRing R] {M : ℕ}
    (σ : Equiv.Perm (Fin M)) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Matrix-vector multiplication intertwines with `permuteMatrix`. -/
theorem permuteMatrix_mulVec_permMatrix {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N))
    (W : Matrix (Fin M) (Fin N) R) (x : Fin N → R) :
    permuteMatrix σ τ W *ᵥ (τ.permMatrix R *ᵥ x) = σ.permMatrix R *ᵥ (W *ᵥ x) := by
  unfold permuteMatrix
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (σ.permMatrix R * W),
    transpose_permMatrix_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- Elementwise activations commute with permutation matrices (`main.tex:508, 528`). -/
theorem comp_permMatrix_mulVec {R : Type*} [CommRing R] {M : ℕ}
    (σ : Equiv.Perm (Fin M)) (f : R → R) (v : Fin M → R) :
    (fun i => f ((σ.permMatrix R *ᵥ v) i)) = σ.permMatrix R *ᵥ (fun i => f (v i)) := by
  ext i
  simp only [Matrix.permMatrix_mulVec, Function.comp_apply]

/-- Single-layer functional equivalence: permuting weights by `(σ, τ)` and bias by `σ` commutes
exactly with input/output permutation matrices for any elementwise activation `act`
(`main.tex:492, 506-508`). -/
theorem evalLayer_permuteMatrix_forward {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N))
    (W : Matrix (Fin M) (Fin N) R) (b : Fin M → R) (act : R → R) (x : Fin N → R) :
    evalLayer (permuteMatrix σ τ W) (σ.permMatrix R *ᵥ b) act (τ.permMatrix R *ᵥ x) =
      σ.permMatrix R *ᵥ evalLayer W b act x := by
  ext i
  rw [evalLayer_apply, permuteMatrix_mulVec_permMatrix, Matrix.permMatrix_mulVec,
    Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, evalLayer_apply]

/-- Client-side unwrapping for a single FC layer: multiplying the plaintext input by
`P_in = τ.permMatrix R` and the output by `P_out = (σ.permMatrix R)ᵀ` recovers the exact
unpermuted layer output (`main.tex:406, 508`). -/
theorem evalLayer_permuteMatrix {R : Type*} [CommRing R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N))
    (W : Matrix (Fin M) (Fin N) R) (b : Fin M → R) (act : R → R) (x : Fin N → R) :
    (σ.permMatrix R)ᵀ *ᵥ
        evalLayer (permuteMatrix σ τ W) (σ.permMatrix R *ᵥ b) act (τ.permMatrix R *ᵥ x) =
      evalLayer W b act x := by
  rw [evalLayer_permuteMatrix_forward, Matrix.mulVec_mulVec, transpose_permMatrix_mul_self,
    Matrix.one_mulVec]

/-- Total number of non-zero scalar entries in a matrix `W`. -/
def matrixNnz {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) : ℕ :=
  (Finset.univ.filter fun p : Fin M × Fin N => W p.1 p.2 ≠ 0).card

/-- Cardinality formula for `matrixNnz`. -/
theorem matrixNnz_eq_card_filter {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) :
    matrixNnz W = (Finset.univ.filter fun p : Fin M × Fin N => W p.1 p.2 ≠ 0).card := by
  rfl

/-- Row and column permutations preserve the exact number of non-zero weights (sparsity ratio)
while rearranging them across tiles (`main.tex:475, 506`). -/
theorem matrixNnz_permuteMatrix {R : Type*} [CommRing R] [DecidableEq R] {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R) :
    matrixNnz (permuteMatrix σ τ W) = matrixNnz W := by
  unfold matrixNnz
  refine Finset.card_bij (fun p _ => (σ p.1, τ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permuteMatrix_apply] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ.injective h.1) (τ.injective h.2)
  · intro p hp
    refine ⟨(σ.symm p.1, τ.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permuteMatrix_apply,
      Equiv.apply_symm_apply] at hp ⊢
    exact hp

/-- Row and column permutations preserve the total L1 norm of a real weight matrix. -/
theorem sum_abs_permuteMatrix {M N : ℕ}
    (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) ℝ) :
    ∑ i : Fin M, ∑ j : Fin N, |permuteMatrix σ τ W i j| = ∑ i : Fin M, ∑ j : Fin N, |W i j| := by
  simp_rw [permuteMatrix_apply]
  calc ∑ i : Fin M, ∑ j : Fin N, |W (σ i) (τ j)|
      = ∑ i : Fin M, ∑ j : Fin N, |W (σ i) j| :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp τ (fun j => |W (σ i) j|)
    _ = ∑ i : Fin M, ∑ j : Fin N, |W i j| :=
        Equiv.sum_comp σ (fun i => ∑ j : Fin N, |W i j|)

/-! ### Multi-Layer FC Network Permutation and Exact Equivalence (`main.tex:520-528`) -/

/-- Apply coordinated neuron permutations `π : ∀ k, Equiv.Perm (Fin (dims k))` across all layers
of an `L`-layer `FCNetwork` (`main.tex:520-528`). Layer `k`'s weights transform as
`P_{k+1} * W_k * P_kᵀ` and biases as `P_{k+1} *ᵥ b_k`. -/
def permuteNet {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) :
    FCNetwork R L dims where
  weights k := permuteMatrix (π k.succ) (π k.castSucc) (net.weights k)
  biases k := (π k.succ).permMatrix R *ᵥ net.biases k
  activations := net.activations

/-- Weights of a permuted network. -/
theorem permuteNet_weights {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) (k : Fin L) :
    (permuteNet net π).weights k = permuteMatrix (π k.succ) (π k.castSucc) (net.weights k) := by rfl

/-- Biases of a permuted network. -/
theorem permuteNet_biases {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) (k : Fin L) :
    (permuteNet net π).biases k = (π k.succ).permMatrix R *ᵥ net.biases k := by rfl

/-- Activations are unchanged by `permuteNet`. -/
theorem permuteNet_activations {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) :
    (permuteNet net π).activations = net.activations := by rfl

/-- Applying the identity permutation to every layer leaves the network unchanged. -/
@[simp] theorem permuteNet_one {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) :
    permuteNet net (fun _ => 1) = net := by
  ext k i j
  · simp [permuteNet_weights]
  · simp [permuteNet_biases]
  · rfl

/-- Composition law for multi-layer network permutations. -/
theorem permuteNet_comp {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims)
    (π₁ π₂ : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) :
    permuteNet (permuteNet net π₁) π₂ = permuteNet net (fun k => π₁ k * π₂ k) := by
  ext k i j
  · rw [permuteNet_weights, permuteNet_weights, permuteNet_weights, permuteMatrix_comp]
  · rw [permuteNet_biases, permuteNet_biases, permuteNet_biases, Matrix.mulVec_mulVec,
      ← Matrix.permMatrix_mul]
  · rfl

/-- Inductive layer-by-layer invariant for `evalNetPrefix` under `permuteNet`: the activation
vector at layer `k` is simply permuted by `π k`. -/
theorem evalNetPrefix_permuteNet {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)))
    (k : ℕ) (hk : k ≤ L) (x : Fin (dims 0) → R) :
    evalNetPrefix (permuteNet net π) k hk ((π 0).permMatrix R *ᵥ x) =
      (π ⟨k, Nat.lt_succ_of_le hk⟩).permMatrix R *ᵥ evalNetPrefix net k hk x := by
  induction k with
  | zero =>
    simp only [evalNetPrefix_zero]
    rfl
  | succ k ih =>
    rw [evalNetPrefix_succ, evalNetPrefix_succ, ih (Nat.le_of_succ_le hk)]
    exact evalLayer_permuteMatrix_forward (π ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (π ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
      (net.weights ⟨k, hk⟩) (net.biases ⟨k, hk⟩) (net.activations ⟨k, hk⟩)
      (evalNetPrefix net k (Nat.le_of_succ_le hk) x)

/-- **Main Functional Equivalence Theorem (`main.tex:414, 508, 520-528`, `fig:permute_ex`)**:
Permuting all neurons of an `L`-layer fully connected network by arbitrary layer permutations `π`
produces an identical inference function once the client multiplies the plaintext input by
`P_in = (π 0).permMatrix R` and the plaintext output by `P_out = (π (Fin.last L)).permMatrix Rᵀ`.
-/
theorem evalNet_permuteNet {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)))
    (x : Fin (dims 0) → R) :
    ((π (Fin.last L)).permMatrix R)ᵀ *ᵥ
        evalNet (permuteNet net π) ((π 0).permMatrix R *ᵥ x) =
      evalNet net x := by
  rw [evalNet_eq_prefix, evalNet_eq_prefix, evalNetPrefix_permuteNet]
  exact (by
    rw [Matrix.mulVec_mulVec, transpose_permMatrix_mul_self, Matrix.one_mulVec] :
      ((π (Fin.last L)).permMatrix R)ᵀ *ᵥ
        ((π (Fin.last L)).permMatrix R *ᵥ evalNetPrefix net L le_rfl x) =
      evalNetPrefix net L le_rfl x)

/-- Permuting only hidden layers (`π 0 = 1` and `π (Fin.last L) = 1`) preserves network inference
identically with zero client-side input/output operations. -/
theorem evalNet_permuteNet_hidden {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)))
    (h0 : π 0 = 1) (hL : π (Fin.last L) = 1) (x : Fin (dims 0) → R) :
    evalNet (permuteNet net π) x = evalNet net x := by
  have h := evalNet_permuteNet net π x
  simp only [h0, hL, Matrix.permMatrix_one, Matrix.transpose_one, Matrix.one_mulVec] at h
  exact h

/-- **Autoencoder MSE Loss Preservation (`main.tex:528, 601`)**:
Client-unwrapped inference on any permuted real `FCNetwork` achieves the exact same MSE loss
against any target vector `y` (in particular `y = x` for autoencoders). -/
theorem mseLoss_permuteNet {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork ℝ L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)))
    (x : Fin (dims 0) → ℝ) (y : Fin (dims (Fin.last L)) → ℝ) :
    mseLoss (((π (Fin.last L)).permMatrix ℝ)ᵀ *ᵥ
        evalNet (permuteNet net π) ((π 0).permMatrix ℝ *ᵥ x)) y =
      mseLoss (evalNet net x) y := by
  rw [evalNet_permuteNet net π x]

/-- Even without applying `P_out` on the output, permuting the target vector by `π (Fin.last L)`
preserves MSE loss identically because permutation matrices are orthogonal. -/
theorem mseLoss_permuteNet_raw {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork ℝ L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)))
    (x : Fin (dims 0) → ℝ) (y : Fin (dims (Fin.last L)) → ℝ) :
    mseLoss (evalNet (permuteNet net π) ((π 0).permMatrix ℝ *ᵥ x))
        ((π (Fin.last L)).permMatrix ℝ *ᵥ y) =
      mseLoss (evalNet net x) y := by
  rw [evalNet_eq_prefix, evalNet_eq_prefix, evalNetPrefix_permuteNet]
  exact (by
    rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec, mseLoss_comp_perm] :
      mseLoss ((π (Fin.last L)).permMatrix ℝ *ᵥ evalNetPrefix net L le_rfl x)
        ((π (Fin.last L)).permMatrix ℝ *ᵥ y) = mseLoss (evalNetPrefix net L le_rfl x) y)

/-! ### Tandem Concatenation and Bipartite Alternating Passes (`main.tex:523-526`) -/

/-- **Tandem Concatenation Equivalence (`main.tex:523-524`, `fig:multi-layer`)**:
Shuffling neurons in an internal layer `B` by `σ` acts identically on the horizontally concatenated
matrix `[W_{AB} | W_{BC}ᵀ]` as row-permuting `W_{AB}` and column-permuting `W_{BC}` in tandem. -/
theorem tandem_fromCols_rowPermute {R : Type*} [CommRing R] {dA dB dC : ℕ}
    (σ : Equiv.Perm (Fin dB))
    (W_AB : Matrix (Fin dB) (Fin dA) R) (W_BC : Matrix (Fin dC) (Fin dB) R) :
    σ.permMatrix R * Matrix.fromCols W_AB W_BCᵀ =
      Matrix.fromCols (permuteMatrix σ 1 W_AB) (permuteMatrix 1 σ W_BC)ᵀ := by
  ext i (j | j)
  · simp only [Matrix.fromCols_apply_inl, permuteMatrix_apply, Equiv.Perm.one_apply]
    have h := congr_fun (Matrix.permMatrix_mulVec σ
      (v := fun r => Matrix.fromCols W_AB W_BCᵀ r (Sum.inl j))) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Function.comp_apply,
      Matrix.fromCols_apply_inl] using h
  · simp only [Matrix.fromCols_apply_inr, Matrix.transpose_apply, permuteMatrix_apply,
      Equiv.Perm.one_apply]
    have h := congr_fun (Matrix.permMatrix_mulVec σ
      (v := fun r => Matrix.fromCols W_AB W_BCᵀ r (Sum.inr j))) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Function.comp_apply,
      Matrix.fromCols_apply_inr, Matrix.transpose_apply] using h

/-- Restrict a multi-layer permutation family `π` to odd-indexed layers (layers B, D, F, ... in
`main.tex:524`), fixing all even-indexed layers. -/
def oddLayerPerm {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) :
    ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)) :=
  fun k => if k.val % 2 = 1 then π k else 1

/-- Layerwise formula for `oddLayerPerm`. -/
theorem oddLayerPerm_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) (k : Fin (L + 1)) :
    oddLayerPerm π k = if k.val % 2 = 1 then π k else 1 := by
  rfl

/-- Restrict a multi-layer permutation family `π` to even-indexed layers (layers A, C, E, ... in
`main.tex:525`), fixing all odd-indexed layers. -/
def evenLayerPerm {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) :
    ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k)) :=
  fun k => if k.val % 2 = 0 then π k else 1

/-- Layerwise formula for `evenLayerPerm`. -/
theorem evenLayerPerm_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) (k : Fin (L + 1)) :
    evenLayerPerm π k = if k.val % 2 = 0 then π k else 1 := by
  rfl

/-- In an odd-layer pass, every even-indexed weight matrix has only its rows permuted, while every
odd-indexed weight matrix has only its columns permuted (`main.tex:524`). -/
theorem permuteNet_oddLayerPerm_weights {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) (k : Fin L) :
    (permuteNet net (oddLayerPerm π)).weights k =
      if k.val % 2 = 0 then
        permuteMatrix (π k.succ) 1 (net.weights k)
      else
        permuteMatrix 1 (π k.castSucc) (net.weights k) := by
  rw [permuteNet_weights]
  unfold oddLayerPerm
  by_cases h : k.val % 2 = 0
  · have hsucc : k.succ.val % 2 = 1 := by simp only [Fin.val_succ]; omega
    have hcast : k.castSucc.val % 2 ≠ 1 := by simp only [Fin.val_castSucc]; omega
    simp only [h, ↓reduceIte, hsucc, hcast]
  · have hsucc : k.succ.val % 2 ≠ 1 := by simp only [Fin.val_succ]; omega
    have hcast : k.castSucc.val % 2 = 1 := by simp only [Fin.val_castSucc]; omega
    simp only [h, ↓reduceIte, hsucc, hcast]

/-- In an even-layer pass, every even-indexed weight matrix has only its columns permuted, while
every odd-indexed weight matrix has only its rows permuted (`main.tex:525`). -/
theorem permuteNet_evenLayerPerm_weights {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) (k : Fin L) :
    (permuteNet net (evenLayerPerm π)).weights k =
      if k.val % 2 = 0 then
        permuteMatrix 1 (π k.castSucc) (net.weights k)
      else
        permuteMatrix (π k.succ) 1 (net.weights k) := by
  rw [permuteNet_weights]
  unfold evenLayerPerm
  by_cases h : k.val % 2 = 0
  · have hsucc : k.succ.val % 2 ≠ 0 := by simp only [Fin.val_succ]; omega
    have hcast : k.castSucc.val % 2 = 0 := by simp only [Fin.val_castSucc]; omega
    simp only [h, ↓reduceIte, hsucc, hcast]
  · have hsucc : k.succ.val % 2 = 0 := by simp only [Fin.val_succ]; omega
    have hcast : k.castSucc.val % 2 ≠ 0 := by simp only [Fin.val_castSucc]; omega
    simp only [h, ↓reduceIte, hsucc, hcast]

/-- Odd and even bipartite passes compose in either order to yield the full multi-layer
permutation `π` (`main.tex:524-526`). -/
theorem permuteNet_odd_even_eq {R : Type*} [CommRing R] {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (net : FCNetwork R L dims) (π : ∀ k : Fin (L + 1), Equiv.Perm (Fin (dims k))) :
    permuteNet (permuteNet net (oddLayerPerm π)) (evenLayerPerm π) = permuteNet net π := by
  rw [permuteNet_comp net]
  congr 1
  funext k
  unfold oddLayerPerm evenLayerPerm
  by_cases h : k.val % 2 = 0
  · simp [h]
  · have h1 : k.val % 2 = 1 := by omega
    simp [h1]

/-- Finite termination bound for iterative zero-tile-improving permutation sweeps
(`main.tex:516, 526`): any strictly-improving sequence of `S` steps satisfies
`S ≤ networkTotalTiles dims t₁ t₂ - networkZeroTileCount (seq 0) t₁ t₂`. -/
theorem strict_zeroTile_ascent_steps_le {R : Type*} [Zero R] [DecidableEq R]
    {L : ℕ} {dims : Fin (L + 1) → ℕ} {t₁ t₂ S : ℕ}
    (seq : ℕ → FCNetwork R L dims)
    (hstrict : ∀ r < S,
      networkZeroTileCount (seq r) t₁ t₂ < networkZeroTileCount (seq (r + 1)) t₁ t₂) :
    S ≤ networkTotalTiles dims t₁ t₂ - networkZeroTileCount (seq 0) t₁ t₂ := by
  have hgain : ∀ r ≤ S, networkZeroTileCount (seq 0) t₁ t₂ + r ≤
      networkZeroTileCount (seq r) t₁ t₂ := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      have hstep := hstrict r (Nat.lt_of_succ_le hr)
      omega
  have hS := hgain S le_rfl
  have hmax := networkZeroTileCount_le_totalTiles (seq S) t₁ t₂
  omega

/-! ### Hamming-Distance Clustering Connection (`main.tex:512-518`) -/

/-- Binary support vector of row `i` of `W`: non-zero entries map to `true` (`1`), zero entries
map to `false` (`0`), matching `main.tex:517`. -/
def rowSupport {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) (i : Fin M) : Fin N → Bool :=
  fun j => supportMask W i j

/-- Entry formula for `rowSupport`. -/
theorem rowSupport_apply {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (W : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    rowSupport W i j = decide (W i j ≠ 0) :=
  supportMask_apply W i j

/-- Column permutations leave pairwise row Hamming distances identically invariant
(`main.tex:516-517`). -/
theorem hammingDist_rowSupport_colPermute {R : Type*} [CommRing R] [DecidableEq R] {M N : ℕ}
    (τ : Equiv.Perm (Fin N)) (W : Matrix (Fin M) (Fin N) R) (i₁ i₂ : Fin M) :
    hammingDist (rowSupport (permuteMatrix 1 τ W) i₁) (rowSupport (permuteMatrix 1 τ W) i₂) =
      hammingDist (rowSupport W i₁) (rowSupport W i₂) := by
  unfold hammingDist
  refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowSupport_apply,
      permuteMatrix_apply, Equiv.Perm.one_apply] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact τ.injective h
  · intro j hj
    refine ⟨τ.symm j, ?_, Equiv.apply_symm_apply τ j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowSupport_apply,
      permuteMatrix_apply, Equiv.Perm.one_apply, Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- Predicate asserting that a binary centroid vector `c : Fin N → Bool` has at least one `true`
entry inside column-tile block `bj`. -/
@[expose] def centroidBlockActive {N : ℕ} (c : Fin N → Bool) (t₂ : ℕ)
    (bj : Fin (ceilDiv N t₂)) : Prop :=
  ∃ (q : Fin t₂) (hq : bj.val * t₂ + q.val < N), c ⟨bj.val * t₂ + q.val, hq⟩ = true

/-- Decidability of `centroidBlockActive`. -/
instance instDecidableCentroidBlockActive {N : ℕ} (c : Fin N → Bool) (t₂ : ℕ)
    (bj : Fin (ceilDiv N t₂)) : Decidable (centroidBlockActive c t₂ bj) :=
  inferInstanceAs (Decidable (∃ (q : Fin t₂) (hq : bj.val * t₂ + q.val < N),
    c ⟨bj.val * t₂ + q.val, hq⟩ = true))

/-- If every in-bounds row in tile row-block `bi` has Hamming distance `0` to a binary centroid
`c`, then tile `(bi, bj)` is a zero tile whenever `c` is inactive on column-block `bj`
(`main.tex:515-517`). -/
theorem isZeroTile_of_hammingDist_zero {R : Type*} [Zero R] [DecidableEq R]
    {M N t₁ t₂ : ℕ} (W : Matrix (Fin M) (Fin N) R)
    (bi : Fin (ceilDiv M t₁)) (bj : Fin (ceilDiv N t₂)) (c : Fin N → Bool)
    (hdist : ∀ (r : Fin t₁) (hr : bi.val * t₁ + r.val < M),
      hammingDist (rowSupport W ⟨bi.val * t₁ + r.val, hr⟩) c = 0)
    (hcent : ¬ centroidBlockActive c t₂ bj) :
    IsZeroTile W t₁ t₂ bi bj := by
  rw [isZeroTile_iff_forall]
  intro r q hr hq
  have heq : rowSupport W ⟨bi.val * t₁ + r.val, hr⟩ = c :=
    hammingDist_eq_zero.mp (hdist r hr)
  have hcfalse : c ⟨bj.val * t₂ + q.val, hq⟩ = false := by
    cases hval : c ⟨bj.val * t₂ + q.val, hq⟩ with
    | false => rfl
    | true => exact False.elim (hcent ⟨q, hq, hval⟩)
  have hsupp := congr_fun heq ⟨bj.val * t₂ + q.val, hq⟩
  rw [rowSupport_apply, hcfalse, decide_eq_false_iff_not, not_not] at hsupp
  exact hsupp

/-- **Quantitative Hamming-Clustering Active-Tile Upper Bound (`main.tex:512-518`)**:
For any tile row-block `bi` and any binary cluster centroid `c : Fin N → Bool`, the number of
active (non-zero) tiles in row-block `bi` is at most the number of active column-blocks of `c`
plus the sum of Hamming distances from the rows in block `bi` to `c`. Minimizing the cluster
Hamming distance directly raises a guaranteed lower bound on the number of zero tiles. -/
theorem activeTilesInRowBlock_le_centroid_add_hammingDist {R : Type*} [Zero R] [DecidableEq R]
    {M N t₁ t₂ : ℕ} (ht₂ : 0 < t₂) (W : Matrix (Fin M) (Fin N) R)
    (bi : Fin (ceilDiv M t₁)) (c : Fin N → Bool) :
    (Finset.univ.filter fun bj : Fin (ceilDiv N t₂) => ¬ IsZeroTile W t₁ t₂ bi bj).card ≤
      (Finset.univ.filter fun bj : Fin (ceilDiv N t₂) => centroidBlockActive c t₂ bj).card +
      ∑ r : Fin t₁,
        if hr : bi.val * t₁ + r.val < M then
          hammingDist (rowSupport W ⟨bi.val * t₁ + r.val, hr⟩) c
        else 0 := by
  classical
  let A : Finset (Fin (ceilDiv N t₂)) :=
    Finset.univ.filter fun bj => ¬ IsZeroTile W t₁ t₂ bi bj
  let C : Finset (Fin (ceilDiv N t₂)) :=
    Finset.univ.filter fun bj => centroidBlockActive c t₂ bj
  let D : Finset (Fin (ceilDiv N t₂)) := A \ C
  have hAC : A.card ≤ C.card + D.card := by
    have hsub : A ⊆ C ∪ D := fun bj hbj => by
      by_cases hC : bj ∈ C
      · exact Finset.mem_union_left D hC
      · exact Finset.mem_union_right C (Finset.mem_sdiff.mpr ⟨hbj, hC⟩)
    calc A.card ≤ (C ∪ D).card := Finset.card_le_card hsub
      _ ≤ C.card + D.card := Finset.card_union_le C D
  suffices hD : D.card ≤ ∑ r : Fin t₁,
      if hr : bi.val * t₁ + r.val < M then
        hammingDist (rowSupport W ⟨bi.val * t₁ + r.val, hr⟩) c
      else 0 by
    exact le_trans hAC (Nat.add_le_add_left hD C.card)
  -- Each excess active block `bj ∈ D` has a witnessing mismatch `(r, j)` with `j / t₂ = bj`.
  let MSet : Finset (Fin t₁ × Fin N) :=
    Finset.univ.filter fun p =>
      if hr : bi.val * t₁ + p.1.val < M then
        rowSupport W ⟨bi.val * t₁ + p.1.val, hr⟩ p.2 ≠ c p.2
      else False
  have hMSet_card : MSet.card = ∑ r : Fin t₁,
      if hr : bi.val * t₁ + r.val < M then
        hammingDist (rowSupport W ⟨bi.val * t₁ + r.val, hr⟩) c
      else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : bi.val * t₁ + r.val < M
    · simp only [hr, ↓reduceDIte, ← Finset.card_filter, hammingDist]
    · simp only [hr, ↓reduceDIte, ite_false, Finset.sum_const_zero]
  rw [← hMSet_card]
  -- Map each mismatch `p ∈ MSet` to its column-tile block `p.2 / t₂`, surjecting onto `D`.
  refine Finset.card_le_card_of_surjOn
    (fun p : Fin t₁ × Fin N => ⟨p.2.val / t₂, div_lt_ceilDiv p.2.isLt ht₂⟩) ?_
  intro bj hbj
  have hA : ¬ IsZeroTile W t₁ t₂ bi bj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbj).1).2
  have hC : ¬ centroidBlockActive c t₂ bj := fun h =>
    (Finset.mem_sdiff.mp hbj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ bj, h⟩)
  rw [isZeroTile_iff_forall] at hA
  push Not at hA
  rcases hA with ⟨r, q, hr, hq, hne⟩
  refine ⟨(r, ⟨bj.val * t₂ + q.val, hq⟩), ?_, ?_⟩
  · simp only [Finset.mem_coe, MSet, Finset.mem_filter, Finset.mem_univ, true_and, hr, ↓reduceDIte]
    have hcfalse : c ⟨bj.val * t₂ + q.val, hq⟩ = false := by
      cases hval : c ⟨bj.val * t₂ + q.val, hq⟩ with
      | false => rfl
      | true => exact False.elim (hC ⟨q, hq, hval⟩)
    rw [rowSupport_apply, hcfalse, decide_eq_true hne]
    decide
  · apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.mul_add_div ht₂, Nat.div_eq_of_lt q.isLt, add_zero]

end Papers.arxiv_2207_03384
